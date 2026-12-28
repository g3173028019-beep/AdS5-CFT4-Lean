import AdS5CFT4.Localization.WallMassRayFactor
import AdS5CFT4.Localization.WallVacuum
/-! True quotient on regular Weyl-ray FI, and regularization of arbitrary
mass collisions through the original nested quiver integral. -/
noncomputable section
open Real Finset Matrix Filter
open scoped Topology
namespace AdS5CFT4.Localization.WallMassRay
open WallHyper WallQuiver WallEnvelope WallRootLimit WallVacuum WallZeroIntegral WallConfluent
theorem regular_ratio {n : ℕ} (m : E n) (M : Function.Injective m) {t : ℝ} (T : 0<t) :
    Z n m (line n 0 t)=rootProd (fun i j : Fin n ↦ massPair ((j:ℝ)-(i:ℝ)) t (m i) (m j)) := by
  let e:=line n 0 t
  have I := line_inj (n:=n) 0 T
  have H := WallClosed.cleared m e I
  have J:(A m e).det=rootProd (fun i j:Fin n ↦Complex.I*(s (m j-m i):ℂ)*(s (e j-e i):ℂ)*
        massPair ((j:ℝ)-(i:ℝ)) t (m i) (m j)):=by
    change (A m (line n 0 t)).det=_
    rw [linear_det,plane_zero,one_mul,det_vandermonde];simp_rw [←filter_lt_eq_Ioi]
    apply roots_congr
    intro i j K
    have D:0<(j:ℝ)-(i:ℝ):=sub_pos.mpr (by exact_mod_cast (show i.val<j.val from K))
    have Q:e j-e i=t*((j:ℝ)-(i:ℝ)):=by unfold e line;ring
    rw [Q]; exact exact_pair ((j:ℝ)-(i:ℝ)) t (m i) (m j) D
  have F:rootProd (fun i j:Fin n ↦Complex.I*(s (m j-m i):ℂ)*(s (e j-e i):ℂ)*
        massPair ((j:ℝ)-(i:ℝ)) t (m i) (m j))=
      (B e*(Δ m:ℂ))*rootProd (fun i j:Fin n ↦massPair ((j:ℝ)-(i:ℝ)) t (m i) (m j)):=by
    rw [product,product,product,WallRootLimit.const]
    unfold rootProd B WallQuiver.h Δ AdS4CFT3.QuantumGas.pairProd
    simp only [Complex.ofReal_prod];ring
  rw [J,F] at H
  have X:(Δ m:ℂ)≠0:=by exact_mod_cast Δ_nonzero M
  have Y:(Δ e:ℂ)≠0:=by exact_mod_cast Δ_nonzero I
  have D:B e≠0:=mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) Y
  exact mul_left_cancel₀ (mul_ne_zero D X) H
def massApprox {n : ℕ} (m : E n) (k : ℕ) : E n := fun i ↦m i+t k*(i:ℝ)
theorem approx_point {n : ℕ} (m : E n) (i : Fin n) :
    Tendsto (fun k ↦massApprox m k i) atTop (𝓝 (m i)) := by
  simpa [massApprox] using (tendsto_const_nhds (x:=m i)).add (tlim.mul_const (i:ℝ))
theorem approx_bound {n : ℕ} (m : E n) (k : ℕ) (i : Fin n) :
    |massApprox m k i|≤(∑j,|m j|)+(n:ℝ) := by
  have T:t k≤1:=by unfold t;rw [div_le_one (by positivity)];linarith [show 0≤(k:ℝ) by positivity]
  have P:0≤(i:ℝ):=by positivity
  have J:(i:ℝ)≤n:=by exact_mod_cast i.isLt.le
  unfold massApprox
  calc _≤|m i|+|t k*(i:ℝ)|:=abs_add_le ..
    _=|m i|+t k*(i:ℝ):=by rw [abs_of_nonneg (mul_nonneg (tpos k).le P)]
    _≤_:=add_le_add (WallZeroIntegral.bound_one m i) ((mul_le_of_le_one_left P T).trans J)
theorem approx_injective {n : ℕ} (m : E n) :
    ∀ᶠ k : ℕ in atTop,Function.Injective (massApprox m k) := by
  have J : ∀ᶠ k : ℕ in atTop,∀i j : Fin n,i≠j→massApprox m k i≠massApprox m k j := by
    apply eventually_all.2;intro i
    apply eventually_all.2;intro j
    by_cases Q:i=j
    · exact Eventually.of_forall (fun _ h ↦(h Q).elim)
    by_cases R:m i=m j
    · exact Eventually.of_forall (fun k _ H ↦by
        unfold massApprox at H
        rw [R] at H
        have F:(i:ℝ)=(j:ℝ):=by
          apply mul_left_cancel₀ (tpos k).ne'
          linarith
        exact Q (Fin.ext (by exact_mod_cast F)))
    · have L := (approx_point m i).sub (approx_point m j)
      have N := L.eventually_ne (sub_ne_zero.mpr R)
      exact N.mono (fun k H _ ↦sub_ne_zero.mp H)
  exact J.mono (fun k H i j R ↦by by_contra Q;exact H i j Q R)
theorem all_mass_quiver {n : ℕ} (m : E n) :
    Z n m 0=(WallFreeRate.value n:ℂ)*rootProd (fun i j:Fin n ↦(b (π*(m j-m i)):ℂ)⁻¹) := by
  have L := approach (massApprox m) m 0 ((∑j,|m j|)+(n:ℝ))
    (approx_bound m) (approx_point m)
  have R : Tendsto (fun k ↦rootProd (fun i j:Fin n ↦
        massPair ((j:ℝ)-(i:ℝ)) (t k) (massApprox m k i) (massApprox m k j))) atTop
      (𝓝 (rootProd (fun i j:Fin n ↦((q*((j:ℝ)-(i:ℝ)):ℝ):ℂ)⁻¹*(b (π*(m j-m i)):ℂ)⁻¹))) := by
    unfold rootProd
    apply tendsto_finsetProd;intro i _
    apply tendsto_finsetProd;intro j J
    exact pair_limit _ (sub_pos.mpr (by exact_mod_cast (show i.val<j.val from (mem_filter.mp J).2))) t
      (fun k ↦massApprox m k i) (fun k ↦massApprox m k j) (m i) (m j) tlim
      (approx_point m i) (approx_point m j)
  rw [product,scale] at R
  have E : (fun k ↦ Z n (massApprox m k) (ray n 0 k)) =ᶠ[atTop] (fun k ↦rootProd
      (fun i j:Fin n ↦massPair ((j:ℝ)-(i:ℝ)) (t k) (massApprox m k i) (massApprox m k j))) := by
    filter_upwards [approx_injective m] with k K
    simpa [ray] using regular_ratio (massApprox m k) K (tpos k)
  exact tendsto_nhds_unique (L.congr' E) R
#print axioms regular_ratio
#print axioms all_mass_quiver
end AdS5CFT4.Localization.WallMassRay
