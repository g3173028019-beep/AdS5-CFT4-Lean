import AdS5CFT4.Gauge.GlobalDiracClifford
import AdS5CFT4.Gauge.GlobalDiracRescale
import AdS5CFT4.Gauge.GlobalDiracRotation
/-! True spinor separation in the original five-dimensional
Lorentzian Dirac operator. The angular input is an eigenvector
of the actual two-component S³ Dirac operator, built from the
intrinsic spin connection: D_{S³}Y=−iκY. The local coframe
rescale cancels the measured radial connection. Thus the
Hamiltonian used in the radial polynomial construction is the
original Dirac equation, not a numerically fit spectrum. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalDirac
open Matrix Complex AdS5CFT4.SUSY AdS5CFT4.SUSY.SchurKK
open RNDirac (Ix)
open scoped BigOperators

abbrev TwoVector:=Two→ℂ
abbrev FourVector:=Spin→ℂ
def spinPair(f g:ℂ)(Y:TwoVector):FourVector:=Sum.elim (f•Y) (g•Y)
theorem gRad_pair(f g:ℂ)(Y:TwoVector):
    gRad*ᵥspinPair f g Y=spinPair (-g) (-f) Y:=by
  rw [gRad,Matrix.fromBlocks_mulVec]
  ext i;rcases i with i|i <;>simp [spinPair,Function.comp_def,Matrix.neg_mulVec,smul_eq_mul] <;>ring
theorem gTime_pair(f g:ℂ)(Y:TwoVector):
    gTime*ᵥspinPair f g Y=spinPair (I*f) (-I*g) Y:=by
  rw [gTime,Matrix.fromBlocks_mulVec]
  ext i;rcases i with i|i <;>simp [spinPair,Function.comp_def,Matrix.smul_mulVec,Matrix.neg_mulVec,smul_eq_mul] <;>ring
theorem gAngle_pair(i:Fin 3)(f g:ℂ)(Y:TwoVector):
    gAngle i*ᵥspinPair f g Y=spinPair (-I*g) (I*f) (sig i*ᵥY):=by
  rw [gAngle,Matrix.fromBlocks_mulVec]
  have A:(spinPair f g Y ∘ Sum.inl)=f•Y:=rfl
  have B:(spinPair f g Y ∘ Sum.inr)=g•Y:=rfl
  rw [A,B,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.mulVec_smul,Matrix.mulVec_smul]
  ext i;rcases i with i|i <;>simp [spinPair,smul_smul,Matrix.mulVec_smul]
theorem diag_pair(M:Bispinor)(f g:ℂ)(Y:TwoVector):
    diagLift M*ᵥspinPair f g Y=spinPair f g (M*ᵥY):=by
  change fromBlocks M 0 0 M*ᵥspinPair f g Y=_
  rw [Matrix.fromBlocks_mulVec]
  have A:(spinPair f g Y ∘ Sum.inl)=f•Y:=rfl
  have B:(spinPair f g Y ∘ Sum.inr)=g•Y:=rfl
  rw [A,B,Matrix.mulVec_smul,Matrix.mulVec_smul]
  simp [spinPair,Matrix.mulVec_smul]
theorem pair_add(f g a b:ℂ)(Y:TwoVector):
    spinPair f g Y+spinPair a b Y=spinPair (f+a) (g+b) Y:=by
  ext i;rcases i with i|i <;>simp [spinPair,add_smul] <;>ring
theorem pair_smul(k f g:ℂ)(Y:TwoVector):k•spinPair f g Y=spinPair (k*f) (k*g) Y:=by
  ext i;rcases i with i|i <;>simp [spinPair,smul_smul,Matrix.mulVec_smul] <;>ring
theorem pair_angular_add(f g:ℂ)(Y Z:TwoVector):
    spinPair f g Y+spinPair f g Z=spinPair f g (Y+Z):=by
  ext i;rcases i with i|i <;>simp [spinPair,smul_add]

def sphereDirac(Y:TwoVector)(D:Fin 3→TwoVector):TwoVector:=
    ∑a:Fin 3,sig a*ᵥ(D a+sphereSpin a*ᵥY)
theorem actual_angular_eigen (κ:ℝ)(f g:ℂ)(Y:TwoVector)(D:Fin 3→TwoVector)
    (eig:sphereDirac Y D=(-I*(κ:ℂ))•Y):
    (∑a:Fin 3,gAngle a*ᵥ(spinPair f g (D a)+angularSpin (angularIndex a)*ᵥspinPair f g Y))=
       spinPair (-(κ:ℂ)*g) ((κ:ℂ)*f) Y:=by
  have E(a:Fin 3):angularSpin (angularIndex a)=diagLift (sphereSpin a):=
    actual_angular_spin a
  simp_rw [E,diag_pair,pair_angular_add,gAngle_pair]
  have A:(∑a:Fin 3,spinPair (-I*g) (I*f) (sig a*ᵥ(D a+sphereSpin a*ᵥY)))=
       spinPair (-I*g) (I*f) (sphereDirac Y D):=by
    ext i
    rcases i with i|i <;>simp [sphereDirac,spinPair,Finset.sum_apply,Finset.mul_sum]
  rw [A,eig]
  ext i
  rcases i with i|i <;>simp [spinPair,smul_eq_mul] <;>ring_nf <;>try (simp [I_sq]) <;>ring

def actualDirac(A B AD BD m:ℝ)(ψ:FourVector)(d:Ix→FourVector):FourVector:=
    (∑μ:Ix,(inverseViel A B μ μ:ℂ) • (gamma μ*ᵥ(d μ+fullSpin A AD BD μ*ᵥψ)))-(m:ℂ)•ψ

theorem original_split {A B:ℝ}(ap:0<A)(bp:0<B)(AD BD m:ℝ)(ψ:FourVector)(d:Ix→FourVector):
    actualDirac A B AD BD m ψ d=
      ((1/A:ℝ):ℂ)•(gRad*ᵥd 0)+((1/A:ℝ):ℂ)•(gTime*ᵥd 4)+
      ((1/B:ℝ):ℂ)•(∑a:Fin 3,gAngle a*ᵥ(d (angularIndex a)+angularSpin (angularIndex a)*ᵥψ))+
      ((AD/(2*A^2)+3*BD/(2*A*B):ℝ):ℂ)•(gRad*ᵥψ)-(m:ℂ)•ψ:=by
  unfold actualDirac
  simp_rw [full_spin_split,Matrix.add_mulVec,←add_assoc,Matrix.mulVec_add,smul_add,Finset.sum_add_distrib]
  have R:(∑μ:Ix,(inverseViel A B μ μ:ℂ)•(gamma μ*ᵥ(radialSpin A AD BD μ*ᵥψ)))=
       ((AD/(2*A^2)+3*BD/(2*A*B):ℝ):ℂ)•(gRad*ᵥψ):=by
    simp_rw [Matrix.mulVec_mulVec,←Matrix.smul_mulVec]
    rw [←Matrix.sum_mulVec]
    change radialContract A B AD BD*ᵥψ=_
    rw [actual_warp_contract ap bp,Matrix.smul_mulVec]
    simp only [Matrix.smul_mulVec];rfl
  rw [R]
  simp [Fin.sum_univ_succ,Fin.sum_univ_three,inverseViel,scale,gamma,angularIndex,
    angular_spin_zero,Matrix.mulVec_add,smul_add,smul_smul,ofReal_inv,one_div] <;>module

def fieldJet(L ρ ω:ℝ)(f g df dg:ℂ)(Y:TwoVector)(D:Fin 3→TwoVector):Ix→FourVector:=
    ![spinPair ((weight L ρ:ℂ)*(df-(warp L ρ:ℂ)*f)) ((weight L ρ:ℂ)*(dg-(warp L ρ:ℂ)*g)) Y,
      spinPair ((weight L ρ:ℂ)*f) ((weight L ρ:ℂ)*g) (D 0),
      spinPair ((weight L ρ:ℂ)*f) ((weight L ρ:ℂ)*g) (D 1),
      spinPair ((weight L ρ:ℂ)*f) ((weight L ρ:ℂ)*g) (D 2),
      spinPair (-I*(ω:ℂ)*(weight L ρ:ℂ)*f) (-I*(ω:ℂ)*(weight L ρ:ℂ)*g) Y]

theorem actual_original_separation {L ρ:ℝ}(lp:0<L)(sp:0<Real.sin ρ)(cp:0<Real.cos ρ)
    (m κ ω f g df dg:ℝ)(Y:TwoVector)(D:Fin 3→TwoVector)
    (eig:sphereDirac Y D=(-I*(κ:ℂ))•Y):
    actualDirac (A L ρ) (B L ρ) (AD L ρ) (BD L ρ) m
      (spinPair ((weight L ρ:ℂ)*(f:ℂ)) ((weight L ρ:ℂ)*(g:ℂ)) Y)
      (fieldJet L ρ ω f g df dg Y D)=
      spinPair (((weight L ρ/A L ρ)*(ω*f-(m*L/Real.cos ρ*f+dg+κ/Real.sin ρ*g)):ℝ):ℂ)
        (((weight L ρ/A L ρ)*(-ω*g-df+κ/Real.sin ρ*f-m*L/Real.cos ρ*g):ℝ):ℂ) Y:=by
  -- The lower component is −ωg−df+κ cscρ f−mA g;
  -- write it directly in the proof so the two original rows have fixed signs.
  have ap:0<A L ρ:=(frame_pos lp sp cp).1
  have bp:0<B L ρ:=(frame_pos lp sp cp).2
  rw [original_split ap bp]
  have G(a:Fin 3):fieldJet L ρ ω f g df dg Y D (angularIndex a)=
      spinPair ((weight L ρ:ℂ)*(f:ℂ)) ((weight L ρ:ℂ)*(g:ℂ)) (D a):=by
    fin_cases a <;>rfl
  simp_rw [G]
  rw [actual_angular_eigen _ _ _ _ _ eig]
  have G0:fieldJet L ρ ω f g df dg Y D 0=
      spinPair ((weight L ρ:ℂ)*(df-(warp L ρ:ℂ)*f)) ((weight L ρ:ℂ)*(dg-(warp L ρ:ℂ)*g)) Y:=rfl
  have G4:fieldJet L ρ ω f g df dg Y D 4=
      spinPair (-I*(ω:ℂ)*(weight L ρ:ℂ)*f) (-I*(ω:ℂ)*(weight L ρ:ℂ)*g) Y:=rfl
  rw [G0,G4]
  have R:(1/B L ρ:ℝ)=(1/A L ρ)*(1/Real.sin ρ):=by
    unfold A B
    field_simp [lp.ne',sp.ne',cp.ne'] <;>ring
  have Wc:AD L ρ/(2*(A L ρ)^2)+3*BD L ρ/(2*A L ρ*B L ρ)=1/A L ρ*warp L ρ:=by
    unfold warp
    field_simp [ap.ne',bp.ne'] <;>ring
  have Mc:(m:ℂ)=((1/A L ρ:ℝ):ℂ)*((m*L/Real.cos ρ:ℝ):ℂ):=by
    norm_cast
    unfold A
    field_simp [lp.ne',cp.ne'] <;>ring
  rw [R,Wc,Mc]
  simp only [gRad_pair,gTime_pair,pair_smul,pair_add]
  ext i
  rcases i with i|i <;>simp [spinPair,smul_eq_mul,Pi.sub_apply]
  all_goals try simp only [ofReal_mul,ofReal_div,ofReal_add,ofReal_sub,ofReal_neg,ofReal_one]
  all_goals ring_nf
  all_goals try simp [I_sq]
  all_goals ring

#print axioms actual_angular_eigen
#print axioms original_split
#print axioms actual_original_separation
end AdS5CFT4.Gauge.GlobalDirac
