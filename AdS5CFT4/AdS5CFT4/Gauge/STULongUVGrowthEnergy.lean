import AdS5CFT4.Gauge.STULongUVResidueBasis
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! Near-UV control without postulating a Frobenius/log
expansion. In the exact residue basis only the nonnegative
diagonal and a controllably small nilpotent/error remain.
An actual differential energy inequality controls every
solution by O(t^{-1/2}); this is sufficient to integrate
all six physical source projections. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset Set
open scoped BigOperators ComplexConjugate
def uvEnergy(z:State15):ℝ:=∑i:Fin 15,Complex.normSq (z i)
theorem uv_energy_nonneg(z:State15):0≤uvEnergy z:=
  Finset.sum_nonneg (fun i _=>Complex.normSq_nonneg (z i))
theorem uv_energy_component(z:State15)(i:Fin 15):‖z i‖^2≤uvEnergy z:=by
  rw [←Complex.normSq_eq_norm_sq]
  exact Finset.single_le_sum (fun j _=>Complex.normSq_nonneg (z j)) (Finset.mem_univ i)
theorem uv_energy_norm(z:State15):‖z‖^2≤uvEnergy z:=by
  have H:‖z‖≤sqrt (uvEnergy z):=by
    apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr
    intro i
    nlinarith [uv_energy_component z i,sq_sqrt (uv_energy_nonneg z),norm_nonneg (z i),sqrt_nonneg (uvEnergy z)]
  nlinarith [sq_sqrt (uv_energy_nonneg z),norm_nonneg z,sqrt_nonneg (uvEnergy z)]
theorem uv_normSq_jet{z:ℝ→ℂ}{t:ℝ}{d:ℂ}(J:HasDerivAt z d t):
    HasDerivAt (fun t=>Complex.normSq (z t)) (2*(conj (z t)*d).re) t:=by
  have A:=reCLM.hasFDerivAt.comp_hasDerivAt t J
  have B:=imCLM.hasFDerivAt.comp_hasDerivAt t J
  change HasDerivAt (fun r=>(z r).re) d.re t at A
  change HasDerivAt (fun r=>(z r).im) d.im t at B
  convert (A.pow 2).add (B.pow 2) using 1
  · funext r;norm_num [Complex.normSq_apply,pow_two]
  · norm_num [Complex.mul_re,pow_two];ring
def uvWork(z d:State15):ℝ:=∑i:Fin 15,2*(conj (z i)*d i).re
theorem uv_energy_jet{z:ℝ→State15}{t:ℝ}{d:State15}(J:HasDerivAt z d t):
    HasDerivAt (fun t=>uvEnergy (z t)) (uvWork (z t) d) t:=
  HasDerivAt.fun_sum (fun i _=>uv_normSq_jet (hasDerivAt_pi.mp J i))
theorem uv_work_add(z a b:State15):uvWork z (a+b)=uvWork z a+uvWork z b:=by
  unfold uvWork
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply,mul_add,Complex.add_re] <;>ring
theorem uv_work_scale(z a:State15)(t:ℝ):uvWork z (t • a)=t*uvWork z a:=by
  unfold uvWork
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring
theorem uv_diag_nonneg(z:State15):0≤uvWork z (uvDiag z):=by
  unfold uvWork
  rw [Finset.sum_eq_single (4:Fin 15)]
  · norm_num [uvDiag,Complex.mul_re]
    nlinarith [sq_nonneg (z 4).re,sq_nonneg (z 4).im]
  · intro i _ hi
    fin_cases i <;>simp_all [uvDiag]
  · simp
theorem uv_work_error_bound(z a:State15)(H:‖a‖≤(1/30:ℝ)*‖z‖):
    -uvEnergy z≤uvWork z a:=by
  have B(i:Fin 15):-(1/15:ℝ)*uvEnergy z≤2*(conj (z i)*a i).re:=by
    have E:-(‖z i‖*‖a i‖)≤(conj (z i)*a i).re:=by
      have T:=Complex.abs_re_le_norm (conj (z i)*a i)
      rw [norm_mul,Complex.norm_conj] at T
      linarith [neg_le_abs (conj (z i)*a i).re]
    have V:‖z i‖*‖a i‖≤(1/30:ℝ)*‖z‖^2:=
      (mul_le_mul (norm_le_pi_norm z i) ((norm_le_pi_norm a i).trans H) (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
    linarith [uv_energy_norm z]
  have S:=Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset (Fin 15)))=>B i)
  simpa [uvWork] using S
theorem actual_uv_growth_energy{z:ℝ→State15}{δ:ℝ}(dp:0<δ)(err:ℝ→State15)
    (J:∀t∈Ioo 0 δ,HasDerivAt z ((t⁻¹:ℝ) • (uvDiag (z t)+err t)) t)
    (H:∀t∈Ioo 0 δ,‖err t‖≤(1/30:ℝ)*‖z t‖):
    MonotoneOn (fun t=>t*uvEnergy (z t)) (Ioo 0 δ):=by
  have K(t:ℝ)(ht:t∈Ioo 0 δ):HasDerivAt (fun t=>t*uvEnergy (z t))
      (uvEnergy (z t)+uvWork (z t) (uvDiag (z t)+err t)) t:=by
    have D:=uv_energy_jet (J t ht)
    apply ((hasDerivAt_id' t).mul D).congr_deriv
    rw [uv_work_scale];simp only [id_eq,one_mul]
    field_simp [ht.1.ne'] <;>ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 δ) (fun t ht=>(K t ht).continuousAt.continuousWithinAt)
    (fun t ht=>(K t (by simpa only [interior_Ioo] using ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  have ht':t∈Ioo 0 δ:=by simpa only [interior_Ioo] using ht
  rw [(K t ht').deriv,uv_work_add]
  linarith [uv_diag_nonneg (z t),uv_work_error_bound (z t) (err t) (H t ht')]
#print axioms uv_energy_norm
#print axioms actual_uv_growth_energy
end AdS5CFT4.Gauge.STULongDual
