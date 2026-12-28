import AdS5CFT4.SUSY.SchurPQKappaModular
/-! Local static oriented string junction at a regular orthonormal
AdS5 product frame point, with time Γ₀ and spatial plane (Γ_r, Γ₁).
The actual tangent is n=(Re c, Im c), where c is the unit phase of
the complex charge. Compare Sen hep-th/9711130 and Dasgupta–Mukhi
hep-th/9711094 for classical planar junction orientation/balance.
Only the local projection at the meeting point is imposed here;
global curved sheet embeddings and backreaction are not supplied. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin

def junctionFrame(c:ℂ)(a:Fin 5)(i:Fin 2):ℝ:=
 if i=0 then de a 0 else c.re*de a rid+c.im*de a 1
def junctionMetric(c:ℂ):Matrix (Fin 2) (Fin 2) ℝ:=
 fun i j=>∑ a:Fin 5,η a*junctionFrame c a i*junctionFrame c a j
lemma phase_components(c:ℂ)(h:‖c‖=1):c.re^2+c.im^2=1:=by
 have E:=Complex.normSq_eq_norm_sq c
 rw [h] at E
 simpa [Complex.normSq_apply,pow_two] using E
theorem junction_metric(c:ℂ)(h:‖c‖=1):
 junctionMetric c=diagonal (fun i:Fin 2=>if i=0 then -1 else 1):=by
 ext i j
 fin_cases i <;>fin_cases j <;>simp [junctionMetric,junctionFrame,de,η,rid,Fin.sum_univ_succ,Matrix.diagonal_apply]
 nlinarith [phase_components c h]
theorem junction_det(c:ℂ)(h:‖c‖=1):Matrix.det (junctionMetric c)= -1:=by
 rw [junction_metric c h,Matrix.det_diagonal]
 norm_num [Fin.prod_univ_succ]
def junctionGamma(c:ℂ)(i:Fin 2):M32:=
 ∑a:Fin 5,(junctionFrame c a i:ℂ) • GALower a
lemma junctionGamma_time(c:ℂ):junctionGamma c 0=GALower 0:=by
 simp [junctionGamma,junctionFrame,de]
lemma junctionGamma_space(c:ℂ):
 junctionGamma c 1=(c.re:ℂ) • GALower rid+(c.im:ℂ) • GALower 1:=by
 simp only [junctionGamma,junctionFrame,show (1:Fin 2)≠0 by decide,if_false,Complex.ofReal_add,
  Complex.ofReal_mul,add_smul,mul_smul,Finset.sum_add_distrib,←Finset.smul_sum]
 simp [de]
def junctionVolume(c:ℂ):M32:=
 ((1/Real.sqrt (-Matrix.det (junctionMetric c)):ℝ):ℂ) • (junctionGamma c 0*junctionGamma c 1)
def junctionJ1:M16:=aK (gLower 0*gLower 1)
def junctionK:M16:=aK (rGamma*gLower 1)
def junctionQ(c:ℂ)(v:V16):V16:=
 c • ((c.re:ℂ) • (f1J *ᵥ majorana16 v)+(c.im:ℂ) • (junctionJ1 *ᵥ majorana16 v))
def junctionκ(c:ℂ)(v:V32):V32:=c • (junctionVolume c *ᵥ majoranaC v)

theorem junction_volume(c:ℂ)(h:‖c‖=1):
 junctionVolume c=(c.re:ℂ) • evenA (gLower 0*rGamma)+
                   (c.im:ℂ) • evenA (gLower 0*gLower 1):=by
 rw [junctionVolume,junction_det c h,junctionGamma_time,junctionGamma_space]
 simp only [neg_neg,Real.sqrt_one,div_one,Complex.ofReal_one,one_smul,mul_add,mul_smul_comm,
   GALower_odd,aa,lower_radial]
theorem junction_positive(c:ℂ)(h:‖c‖=1)(v:V16):
 junctionκ c (left v)=left (junctionQ c v):=by
 rw [junctionκ,junction_volume c h,majorana_left,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec]
 unfold junctionQ f1J junctionJ1
 have E(A:M):evenA A *ᵥ left (majorana16 v)=left (aK A *ᵥ majorana16 v):=by
  ext p;rcases p with p|p <;>
   simp [evenA,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
 rw [E,E,←left_smul,←left_smul,←left_add,←left_smul]
#print axioms junction_metric
#print axioms junction_det
#print axioms junction_volume
#print axioms junction_positive
end AdS5CFT4.SUSY.IIBSpin
