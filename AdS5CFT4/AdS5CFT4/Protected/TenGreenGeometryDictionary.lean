import AdS5CFT4.Protected.TenGreenProductTower
import AdS5CFT4.Protected.TenGreenRadialGeodesic

/-! Match the exact original localized product-chart invariant to the
Lorentz hyperboloid time after translating and scaling the source
to its base point. The polar radius s is obtained from the same
small root used in the full convergent angular series. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Product
open AdS5CFT4.Protected.Witten AdS5CFT4.Localization Real
open scoped BigOperators
theorem actual_hyperboloid_invariant (a x:E4){ρ z:ℝ}(hρ:0<ρ)(hz:0<z):
    Radial.Geometry.time (fun i=>(x i-a i)/ρ) (z/ρ)=zeta a x ρ z:=by
  have H:(∑i:Fin 4,(x i-a i)^2)=dist a x^2:=BPSTDictionary.distance a x
  unfold Radial.Geometry.time Radial.Geometry.sq4 zeta
  simp only [div_pow,←Finset.sum_div,H]
  field_simp [hρ.ne',hz.ne']
  ring
lemma smallRoot_geodesic {ζ:ℝ}(H:1<ζ):
    let r:=smallRoot ζ
    0< -Real.log r∧Radial.radialRoot (-Real.log r)=r∧Real.cosh (-Real.log r)=ζ:=by
  let r:=smallRoot ζ
  obtain ⟨hr,h1,eq⟩:=smallRoot_correct H
  change 0<r at hr
  change r<1 at h1
  change r^2-2*ζ*r+1=0 at eq
  change 0< -Real.log r∧Radial.radialRoot (-Real.log r)=r∧Real.cosh (-Real.log r)=ζ
  refine ⟨neg_pos.mpr (Real.log_neg hr h1),?_,?_⟩
  · unfold Radial.radialRoot;rw [neg_neg,Real.exp_log hr]
  · rw [Real.cosh_eq,Real.exp_neg,neg_neg,Real.exp_log hr]
    field_simp [hr.ne']
    linear_combination eq
theorem original_source_each_layer (k:ℕ):
    kernel5 k=Radial.canonical k:=by
  funext r;rw [raw_read];rfl
#print axioms actual_hyperboloid_invariant
#print axioms smallRoot_geodesic
#print axioms original_source_each_layer
end AdS5CFT4.Protected.TenGreen.Product
