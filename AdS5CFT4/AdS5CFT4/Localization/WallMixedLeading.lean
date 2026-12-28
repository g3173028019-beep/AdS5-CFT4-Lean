import AdS5CFT4.Localization.WallMixedActual
import AdS5CFT4.Localization.WallMixedSincCurvature
/-! The genuine mixed connected mass/FI response, with a controlled
simultaneous small product (mass amplitude times FI spacing).
The individual sources need not have separate small limits. -/
noncomputable section
open Real Finset Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.WallMixed
open WallHyper WallQuiver WallEnvelope WallRootLimit WallAllSource

def mixedResponse{n:ℕ}(m:E n)(v:ℝ):ℝ:=
  ∑i:Fin n,∑j∈univ.filter (i<·),sincResponse ((π*(m j-m i))*v)

def mixedMeasured{n:ℕ}(m:E n)(r t:ℝ):ℝ:=
  -log (crossNorm (fun i↦r*m i) (centeredLine n t))

theorem actual_response{n:ℕ}(m:E n)(r:ℝ){t:ℝ}(T:0<t)
    (B:∀i j:Fin n,|(π*(m j-m i))*(r*t)|<π):
    mixedMeasured m r t=mixedResponse m (r*t):=by
  rw [mixedMeasured,cross_centered _ T]
  have E(i j:Fin n):π*t*(r*m j-r*m i)=(π*(m j-m i))*(r*t):=by ring
  unfold sincProd
  simp only [E]
  rw [WallMassHessian.rootprod_log (fun i j:Fin n↦|sinc ((π*(m j-m i))*(r*t))|)
      (fun i j↦abs_pos.mpr (sinc_pos (B i j)).ne')]
  rw [←sum_neg_distrib]
  unfold mixedResponse
  apply sum_congr rfl;intro i _
  rw [←sum_neg_distrib]
  apply sum_congr rfl;intro j _
  rw [abs_of_pos (sinc_pos (B i j)),sincResponse]

theorem summed_limit{n:ℕ}(m:E n):
    Tendsto (fun v:ℝ↦mixedResponse m v/v^2) (𝓝[≠] (0:ℝ))
      (𝓝 ((π^2/6)*((n:ℝ)*∑i:Fin n,(m i)^2-(∑i:Fin n,m i)^2))) :=by
  have L:Tendsto (fun v:ℝ↦∑i:Fin n,∑j∈univ.filter (i<·),sincResponse ((π*(m j-m i))*v)/v^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (∑i:Fin n,∑j∈univ.filter (i<·),(π*(m j-m i))^2/6)):=by
    apply tendsto_finsetSum;intro i _
    apply tendsto_finsetSum;intro j _
    exact sincResponse_limit _
  have E:(fun v:ℝ↦mixedResponse m v/v^2)=
      (fun v:ℝ↦∑i:Fin n,∑j∈univ.filter (i<·),sincResponse ((π*(m j-m i))*v)/v^2):=by
    funext v
    unfold mixedResponse
    simp only [sum_div]
  have R:(∑i:Fin n,∑j∈univ.filter (i<·),(π*(m j-m i))^2/6)=
      (π^2/6)*((n:ℝ)*∑i:Fin n,(m i)^2-(∑i:Fin n,m i)^2):=by
    rw [←WallMassHessian.root_quadratic,mul_sum]
    simp_rw [mul_sum]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    ring
  rw [E]
  simpa only [R] using L

theorem measured_joint_limit{n:ℕ}(m:E n){ι:Type*}{l:Filter ι}(r t:ι→ℝ)
    (T:∀ᶠi in l,0<t i)
    (P:Tendsto (fun i↦r i*t i) l (𝓝[≠] (0:ℝ))):
    Tendsto (fun i↦mixedMeasured m (r i) (t i)/(r i*t i)^2) l
      (𝓝 ((π^2/6)*((n:ℝ)*∑i:Fin n,(m i)^2-(∑i:Fin n,m i)^2))) :=by
  have B:∀ᶠk in l,∀i j:Fin n,|(π*(m j-m i))*(r k*t k)|<π:=by
    apply eventually_all.2;intro i
    apply eventually_all.2;intro j
    have J: Tendsto (fun k↦|(π*(m j-m i))*(r k*t k)|) l (𝓝 0):=by
      simpa using ((P.mono_right nhdsWithin_le_nhds).const_mul (π*(m j-m i))).abs
    exact J.eventually_lt_const pi_pos
  have E:(fun i↦mixedResponse m (r i*t i)/(r i*t i)^2)=ᶠ[l]
      (fun i↦mixedMeasured m (r i) (t i)/(r i*t i)^2):=by
    filter_upwards [T,B] with k K W
    rw [actual_response m _ K W]
  exact ((summed_limit m).comp P).congr' E
#print axioms measured_joint_limit
end AdS5CFT4.Localization.WallMixed
