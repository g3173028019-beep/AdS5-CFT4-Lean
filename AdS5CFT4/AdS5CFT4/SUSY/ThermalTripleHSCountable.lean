import AdS5CFT4.SUSY.ThermalTripleHSFinite
import Mathlib.Topology.Algebra.InfiniteSum.Real
/-! Actual countable cyclic three-source amplitude is absolutely summable
under three Hilbert--Schmidt bounds. Any finite triple index set lies in
a common physical rectangular cutoff. No rearrangement of a conditionally
convergent thermal three-point trace is needed. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalTriple
open BigOperators Finset Real Filter
open scoped Topology
abbrev Triple:=ℕ×ℕ×ℕ
abbrev Source:=ℕ→ℕ→ℂ

def cycle(a b c:Source)(p:Triple):ℂ:=a p.1 p.2.1*b p.2.1 p.2.2*c p.2.2 p.1

def sqHS(a:Source):ℝ:=∑'p:ℕ×ℕ,‖a p.1 p.2‖^2

def HS(a:Source):Prop:=Summable (fun p:ℕ×ℕ=>‖a p.1 p.2‖^2)

def bound(a b c:Source):ℝ:=Real.sqrt (sqHS a)*Real.sqrt (sqHS b)*Real.sqrt (sqHS c)

lemma cycle_norm(a b c:Source)(p:Triple):
    ‖cycle a b c p‖=cyclicReal (fun i j=>‖a i j‖) (fun i j=>‖b i j‖) (fun i j=>‖c i j‖) p:=by
  simp [cycle,cyclicReal,norm_mul]

lemma hs_below(a:Source)(H:HS a)(s:Finset ℕ):
    hsSq s (fun i j=>‖a i j‖)≤sqHS a:=by
  unfold hsSq sqHS
  exact H.sum_le_tsum _ (fun _ _=>by positivity)

def support3(u:Finset Triple):Finset ℕ:=
  u.image Prod.fst ∪ u.image (fun p=>p.2.1) ∪ u.image (fun p=>p.2.2)

lemma support3_contains(u:Finset Triple):u⊆support3 u ×ˢ (support3 u ×ˢ support3 u):=by
  intro p hp
  rw [Finset.mem_product,Finset.mem_product]
  exact ⟨mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hp)),
    mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hp)),mem_union_right _ (mem_image_of_mem _ hp)⟩

theorem actual_triple_finite_bound(a b c:Source)(ha:HS a)(hb:HS b)(hc:HS c)(u:Finset Triple):
    (∑p∈u,‖cycle a b c p‖)≤bound a b c:=by
  let s:=support3 u
  calc
    _≤∑p∈s ×ˢ (s ×ˢ s),‖cycle a b c p‖:=
      Finset.sum_le_sum_of_subset_of_nonneg (support3_contains u) (fun _ _ _=>norm_nonneg _)
    _≤Real.sqrt (hsSq s (fun i j=>‖a i j‖))*Real.sqrt (hsSq s (fun i j=>‖b i j‖))*
        Real.sqrt (hsSq s (fun i j=>‖c i j‖)):=by
      simp_rw [cycle_norm]
      exact actual_cycle_HS_bound s _ _ _ (fun _ _=>norm_nonneg _) (fun _ _=>norm_nonneg _)
        (fun _ _=>norm_nonneg _)
    _≤_:=by
      unfold bound
      gcongr
      · exact hs_below a ha s
      · exact hs_below b hb s
      · exact hs_below c hc s

theorem actual_triple_abs_summable(a b c:Source)(ha:HS a)(hb:HS b)(hc:HS c):
    Summable (fun p:Triple=>‖cycle a b c p‖):=
  summable_of_sum_le (fun _=>norm_nonneg _) (actual_triple_finite_bound a b c ha hb hc)

theorem actual_triple_abs_bound(a b c:Source)(ha:HS a)(hb:HS b)(hc:HS c):
    (∑'p:Triple,‖cycle a b c p‖)≤bound a b c:=
  (actual_triple_abs_summable a b c ha hb hc).tsum_le_of_sum_le
    (actual_triple_finite_bound a b c ha hb hc)

lemma finite_triple_cofinal:Tendsto (fun s:Finset ℕ=>s ×ˢ (s ×ˢ s)) atTop atTop:=by
  apply tendsto_atTop.mpr
  intro u
  filter_upwards [eventually_ge_atTop (support3 u)] with s hs
  intro p hp
  have J:=support3_contains u hp
  rw [Finset.mem_product,Finset.mem_product] at J ⊢
  exact ⟨hs J.1,hs J.2.1,hs J.2.2⟩

#print axioms actual_triple_abs_summable
#print axioms actual_triple_abs_bound
#print axioms finite_triple_cofinal
end AdS5CFT4.SUSY.ThermalTriple
