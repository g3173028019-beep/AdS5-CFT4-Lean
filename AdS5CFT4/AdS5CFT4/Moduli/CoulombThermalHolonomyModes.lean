import AdS5CFT4.Moduli.CoulombVacuumGaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
/-! A genuine flat Cartan connection around the physical Euclidean
thermal circle. Actual derivative on smooth plane modes and original
finite-color compact adjoint commutator give the shifted momentum.
The thermal antiperiodic spin boundary uses n+1/2 rather than n.
The six internal matrices remain the original scalar background. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombFermion.Holonomy
open Gauge Matrix Complex LandauW SUSY.ClassicalSYM SUSY.IIBSpin CoulombBlock
open scoped BigOperators

def holCov{N:ℕ}(β:ℝ)(θ:Fin N→ℝ)(a:Fin N)(μ:Space):ℝ:=if μ=0 then θ a/β else 0

def holRoot{N:ℕ}(β:ℝ)(θ:Fin N→ℝ)(a b:Fin N)(μ:Space):ℝ:=holCov β θ a μ-holCov β θ b μ

def compactHol{N:ℕ}(β:ℝ)(θ:Fin N→ℝ)(x:Positions N):Bosons N ℂ:=
    pack (fun μ=>diagonal (fun a=> -Complex.I*(holCov β θ a μ:ℂ)))
      (fun I=>diagonal (fun a=> -Complex.I*(x a I:ℂ)))

def smoothHol{N:ℕ}(β:ℝ)(θ:Fin N→ℝ)(x:Positions N):Bosons N Smooth:=
    pack (fun μ=>diagonal (fun a=>const (-Complex.I*(holCov β θ a μ:ℂ))))
      (fun I=>diagonal (fun a=>const (-Complex.I*(x a I:ℂ))))

theorem smoothHol_const_derivative{N:ℕ}(β:ℝ)(θ:Fin N→ℝ)(x:Positions N)(i j:Label):
    slotD continuum i (smoothHol β θ x j)=0:=by
  have G(μ:Space)(v:Fin N→ℂ):
      entryD continuum μ (diagonal (fun a=>const (v a)))=0:=by
    apply Matrix.ext;intro a b
    rw [entryD_apply]
    change continuum.partialD μ (diagonal (fun a=>const (v a)) a b)=0
    by_cases e:a=b
    · subst b;rw [Matrix.diagonal_apply_eq];exact d_constant _ _
    · simp [Matrix.diagonal_apply_ne _ e]
  cases i with
  | inr I=>rfl
  | inl μ=>cases j <;>apply G

theorem smoothHol_flat{N:ℕ}(β:ℝ)(θ:Fin N→ℝ)(x:Positions N)(i j:Label):
    tensor continuum (smoothHol β θ x) i j=0:=by
  simp only [tensor,smoothHol_const_derivative,sub_self,zero_add]
  cases i <;>cases j <;>simp [smoothHol,pack,Gauge.bracket,Matrix.diagonal_mul_diagonal,mul_comm]

theorem actual_temporal_shift{N:ℕ}(β:ℝ)(θ:Fin N→ℝ)(x:Positions N)
    (μ:Space)(X:Colour N Smooth)(a b:Fin N):
    coupled continuum (smoothHol β θ x) (.inl μ) X a b=
      continuum.partialD μ (X a b)+const (-Complex.I*(holRoot β θ a b μ:ℂ))*X a b:=by
  rw [smoothHol,coupled_spacetime]
  simp only [cov,Matrix.add_apply,Gauge.bracket,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,entryD_apply]
  rw [mul_comm (X a b),←sub_mul]
  congr 2
  unfold const holRoot
  rw [←map_sub]
  congr 1
  push_cast;ring

theorem actual_Weyl_temporal_shift{N:ℕ}{V:Type*}[AddCommGroup V][Module ℂ V]
    (β:ℝ)(θ:Fin N→ℝ)(x:Positions N)(p:Space→ℝ)(ψ:OddSpin N V)(i:I10)(μ:Space)
    (hi:labelEquiv i=.inl μ)(s:S32)(a b:Fin N):
    covJet (compactHol β θ x) ψ (fourierJets p ψ) i s a b=
      (Complex.I*((p μ-holRoot β θ a b μ:ℝ):ℂ)) • ψ s a b:=by
  unfold covJet fourierJets
  rw [hi]
  simp only [Sum.elim_inl,Pi.add_apply,Matrix.add_apply,Pi.smul_apply,Matrix.smul_apply]
  change (Complex.I*(p μ:ℂ)) • ψ s a b+
    oddComm (diagonal (fun a=> -Complex.I*(holCov β θ a μ:ℂ))) (ψ s) a b=_
  rw [actual_odd_diag_entry,←add_smul]
  congr 1
  unfold holRoot
  push_cast;ring

theorem actual_Weyl_shift_root{N:ℕ}{V:Type*}[AddCommGroup V][Module ℂ V]
    (β:ℝ)(θ:Fin N→ℝ)(x:Positions N)(p:Space→ℝ)(ψ:OddSpin N V)(i:I10)(s:S32)(a b:Fin N):
    covJet (compactHol β θ x) ψ (fourierJets p ψ) i s a b=
      (Complex.I*(tenCoeff (fun μ=>p μ-holRoot β θ a b μ) (displacement x a b) i:ℂ)) • ψ s a b:=by
  cases h:labelEquiv i with
  | inl μ=>rw [tenCoeff,h];exact actual_Weyl_temporal_shift β θ x p ψ i μ h s a b
  | inr I=>
    unfold covJet fourierJets tenCoeff
    rw [h]
    simp only [Sum.elim_inr,zero_add]
    change oddComm (diagonal (fun a=> -Complex.I*(x a I:ℂ))) (ψ s) a b=_
    rw [actual_odd_diag_entry]
    congr 1
    unfold displacement
    push_cast
    ring

def frequency(β σ:ℝ)(n:ℤ):ℝ:=2*Real.pi*((n:ℝ)+σ)/β
def circleWave(β σ:ℝ)(n:ℤ)(t:ℝ):ℂ:=Complex.exp (((frequency β σ n*t:ℝ):ℂ)*Complex.I)

theorem actual_circle_boundary(β σ:ℝ)(hb:β≠0)(n:ℤ)(t:ℝ):
    circleWave β σ n (t+β)=circleWave β σ n t*Complex.exp (((2*Real.pi*σ:ℝ):ℂ)*Complex.I):=by
  unfold circleWave
  have R:frequency β σ n*β=(n:ℝ)*(2*Real.pi)+2*Real.pi*σ:=by
    unfold frequency;field_simp
  have E:((frequency β σ n*(t+β):ℝ):ℂ)*Complex.I=
      ((frequency β σ n*t:ℝ):ℂ)*Complex.I+
        ((n:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I)+(((2*Real.pi*σ:ℝ):ℂ)*Complex.I):=by
    rw [mul_add,R];push_cast;ring
  rw [E,Complex.exp_add,Complex.exp_add,Complex.exp_intCast_mul]
  have H:Complex.exp (2*(Real.pi:ℂ)*Complex.I)=1:=Complex.exp_two_pi_mul_I
  rw [H,_root_.one_zpow,mul_one]

theorem periodic_circle(β:ℝ)(hb:β≠0)(n:ℤ)(t:ℝ):
    circleWave β 0 n (t+β)=circleWave β 0 n t:=by rw [actual_circle_boundary β 0 hb];simp

theorem thermal_fermion_circle(β:ℝ)(hb:β≠0)(n:ℤ)(t:ℝ):
    circleWave β (1/2) n (t+β)= -circleWave β (1/2) n t:=by
  rw [actual_circle_boundary β (1/2) hb]
  have E:2*Real.pi*(1/2)=Real.pi:=by ring
  rw [E,Complex.exp_pi_mul_I,mul_neg_one]

theorem actual_shifted_frequency{N:ℕ}(β σ:ℝ)(hb:β≠0)(θ:Fin N→ℝ)(a b:Fin N)(n:ℤ):
    frequency β σ n-holRoot β θ a b 0=(2*Real.pi*((n:ℝ)+σ)-(θ a-θ b))/β:=by
  unfold frequency holRoot holCov
  simp only [ite_true]
  rw [sub_div,sub_div]

/-- The actual Lorentz Yukawa root calculation and its literal Wick
symbol were already established on arbitrary real four-covectors;
here the new covector is precisely the independently derived
compact holonomy shift. -/
theorem actual_holonomy_chiral_symbol{N:ℕ}(β σ:ℝ)(θ:Fin N→ℝ)(a b:Fin N)
    (n:ℤ)(k:Fin 3→ℝ)(x:Positions N):
    (Dplus (tenCoeff (Fin.cases (frequency β σ n-holRoot β θ a b 0) k) (displacement x a b)))ᴴ*
      Dplus (tenCoeff (Fin.cases (frequency β σ n-holRoot β θ a b 0) k) (displacement x a b))=
      (((frequency β σ n-holRoot β θ a b 0)^2+∑i,k i^2+massSq (displacement x a b):ℝ):ℂ) • (1:M16):=by
  rw [actual_W_chiral_square]
  unfold Eenergy
  simp [Fin.sum_univ_succ]

#print axioms smoothHol_flat
#print axioms actual_temporal_shift
#print axioms actual_Weyl_shift_root
#print axioms thermal_fermion_circle
#print axioms actual_holonomy_chiral_symbol
end AdS5CFT4.Moduli.CoulombFermion.Holonomy
