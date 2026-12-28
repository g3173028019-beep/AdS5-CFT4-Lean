import AdS5CFT4.Perturbative.KonishiSOvResonantTower

/-! Actual first-resonance homogeneous subtraction of the lowest
Konishi SoV bottom moment. The growing coefficients come from
Eq.(4) gluing and positive-power asymptotics, with their relative χ
signs. The original x asymptotic x(z)~z/g gives g^(2p+3);
normalization i/(gπ) is that of Eq.(7). -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiSOv
open Real Complex MeasureTheory Filter
open scoped Topology ComplexConjugate
set_option backward.isDefEq.respectTransparency false

def growCoeff23(B:Fin 4→ℂ)(G:Matrix (Fin 4) (Fin 4) ℂ):ℂ:=B 1*G 2 0*conj (B 0)
def growCoeff14(B:Fin 4→ℂ)(G:Matrix (Fin 4) (Fin 4) ℂ):ℂ:=B 0*G 3 1*conj (B 1)

def growingKernel(p:ℕ)(g:ℝ)(A B:ℂ)(ε:ℝ)(a:ℕ)(u:ℝ):ℂ:=
  (g:ℂ)^(2*p+3)*(A*leadingMonomial (resonanceDim p ε) p 1 2 (mirrorHalf a) u-
    B*leadingMonomial (resonanceDim p ε) p 0 3 (mirrorHalf a) u)

def growingMoment(p:ℕ)(g:ℝ)(A B:ℂ)(ε:ℝ):ℂ:=
  Complex.I/((g*π:ℝ):ℂ) * ∑'a:ℕ,∫u:ℝ,growingKernel p g A B ε a u

theorem growingKernel_actual(p:ℕ)(g:ℝ)(A B:ℂ)(ε:ℝ)(a:ℕ)(u:ℝ):
    growingKernel p g A B ε a u=
      (g:ℂ)^(2*p+3)*(A*angularAtom ε (mirrorHalf a) u-
        B*(radialAtom ε (mirrorHalf a) u:ℝ)):=by
  rw [growingKernel,(physical_growth_pair p ε (mirrorHalf_pos a) u).1,
    (physical_growth_pair p ε (mirrorHalf_pos a) u).2]
  unfold angularAtom radialAtom
  rw [show ε-1-1=ε-2 by ring]

theorem growing_integral_L1(p:ℕ)(g:ℝ)(A B:ℂ){ε:ℝ}(E:ε≤0)(a:ℕ):
    Integrable (growingKernel p g A B ε a) :=by
  have I:=angularAtom_L1 E (mirrorHalf_pos a)
  have J:Integrable (fun u:ℝ=>(radialAtom ε (mirrorHalf a) u:ℂ)):=(radialAtom_L1 E (mirrorHalf_pos a)).ofReal
  change Integrable (fun u:ℝ=>growingKernel p g A B ε a u)
  simp_rw [growingKernel_actual]
  exact ((I.const_mul A).sub (J.const_mul B)).const_mul _

theorem growing_integral(p:ℕ)(g:ℝ)(A B:ℂ){ε:ℝ}(E:ε≤0)(a:ℕ):
    (∫u:ℝ,growingKernel p g A B ε a u)=
      (g:ℂ)^(2*p+3)*(A*(∫u:ℝ,angularAtom ε (mirrorHalf a) u)-
        B*(radialMass ε (mirrorHalf a):ℝ)):=by
  have I:Integrable (fun u:ℝ=>A*angularAtom ε (mirrorHalf a) u):=(angularAtom_L1 E (mirrorHalf_pos a)).const_mul A
  have J:Integrable (fun u:ℝ=>(radialAtom ε (mirrorHalf a) u:ℂ)):=(radialAtom_L1 E (mirrorHalf_pos a)).ofReal
  have K:Integrable (fun u:ℝ=>B*(radialAtom ε (mirrorHalf a) u:ℂ)):=J.const_mul B
  have L:(∫u:ℝ,(radialAtom ε (mirrorHalf a) u:ℂ))=(radialMass ε (mirrorHalf a):ℝ):=integral_ofReal
  simp_rw [growingKernel_actual]
  rw [integral_const_mul,integral_sub I K,integral_const_mul,integral_const_mul,L]

theorem growing_tower_summable(p:ℕ)(g:ℝ)(A B:ℂ){ε:ℝ}(E:ε<0):
    Summable (fun a:ℕ=>‖∫u:ℝ,growingKernel p g A B ε a u‖):=by
  have S:=(physical_radial_tower E).1
  have T:=(physical_angular_tower E).1
  have U:Summable (fun a:ℕ=>‖(g:ℂ)^(2*p+3)‖*(‖A‖*‖∫u:ℝ,angularAtom ε (mirrorHalf a) u‖+
    ‖B‖*|radialMass ε (mirrorHalf a)|)):=((T.mul_left _).add (S.mul_left _)).mul_left _
  apply Summable.of_nonneg_of_le (fun a=>norm_nonneg _) _ U
  intro a
  rw [growing_integral p g A B E.le,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans_eq (by rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs])

theorem actual_growing_moment(p:ℕ)(g:ℝ)(A B:ℂ){ε:ℝ}(E:ε<0):
    growingMoment p g A B ε=Complex.I/((g*π:ℝ):ℂ)*(g:ℂ)^(2*p+3)*
      (A*angularTower ε-B*(radialTower ε:ℝ)):=by
  have S:Summable (fun a:ℕ=>(radialMass ε (mirrorHalf a):ℂ)):=
    Summable.of_norm (by simpa [Complex.norm_real,Real.norm_eq_abs] using (physical_radial_tower E).1)
  have T:Summable (fun a:ℕ=>∫u:ℝ,angularAtom ε (mirrorHalf a) u):=(physical_angular_tower E).1.of_norm
  unfold growingMoment
  simp_rw [growing_integral p g A B E.le]
  rw [tsum_mul_left,Summable.tsum_sub (T.mul_left A) (S.mul_left B),
    tsum_mul_left,tsum_mul_left,←Complex.ofReal_tsum]
  unfold angularTower radialTower
  ring

theorem actual_growing_first_residue(p:ℕ){g:ℝ}(G:0<g)(A B:ℂ):
    Tendsto (fun ε:ℝ=>((-2*ε:ℝ):ℂ)*growingMoment p g A B ε) (𝓝[<] 0)
      (𝓝 (-2*Complex.I*(g:ℂ)^(2*p+2)*B)):=by
  have R:Tendsto (fun ε:ℝ=>((-2*ε:ℝ):ℂ)*(radialTower ε:ℝ)) (𝓝[<] 0)
      (𝓝 ((2*π:ℝ):ℂ)):=by
    simpa only [Function.comp_def,Complex.ofReal_mul] using Complex.continuous_ofReal.continuousAt.tendsto.comp actual_radial_residue
  have T:=((actual_angular_residue.const_mul A).sub (R.const_mul B)).const_mul (Complex.I/((g*π:ℝ):ℂ)*(g:ℂ)^(2*p+3))
  have E:Complex.I/((g*π:ℝ):ℂ)*(g:ℂ)^(2*p+3)*(A*0-B*((2*π:ℝ):ℂ))=
      -2*Complex.I*(g:ℂ)^(2*p+2)*B:=by
    rw [show 2*p+3=2*p+2+1 by omega,pow_succ]
    push_cast
    field_simp [show (g:ℂ)≠0 by exact_mod_cast G.ne',show (π:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero] <;>ring
  rw [E] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with ε E0
  change Complex.I/((g*π:ℝ):ℂ)*(g:ℂ)^(2*p+3)*(A*(((-2*ε:ℝ):ℂ)*angularTower ε)-
    B*(((-2*ε:ℝ):ℂ)*(radialTower ε:ℝ)))=_
  rw [actual_growing_moment p g A B E0]
  ring

#print axioms actual_growing_moment
#print axioms actual_growing_first_residue
end AdS5CFT4.Perturbative.KonishiSOv
