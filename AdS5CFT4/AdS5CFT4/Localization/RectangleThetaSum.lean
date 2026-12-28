import AdS5CFT4.Localization.RectangleThetaSelect
import AdS5CFT4.Localization.InstantonRectangleSector
/-! # Actual full charge-k theta Fourier projection equals the
conditional arbitrary-rectangle sector amplitude
All original signed lattice vectors contribute through an
absolutely justified genuine period integral. Only the finitely
many positive divisors survive the character projector; the
negative rows double them, cancelling the original lattice 1/2.
This does not prove the all-Young rectangle enumeration.
-/
noncomputable section
open Real Filter MeasureTheory Set Finset Matrix
open scoped Topology
namespace AdS5CFT4.Localization.RectangleBorel
open DGWLattice IIBR4Lattice InstantonRectangle

def vproj(k:ℕ)(y:ℝ)(Y:0 < y)(c d:ℤ):ℝ:=∫x:ℝ,vsrc k y Y ![c,d] x ∂unit

theorem vproj_norm_sum(k:ℕ)(y:ℝ)(Y:0 < y):
    Summable (fun a:ℤ×ℤ↦∫x:ℝ,‖vsrc k y Y ![a.1,a.2] x‖ ∂unit):=by
  have E:Summable (fun a:ℤ×ℤ↦∫x:ℝ,‖vsrc k y Y ((finTwoArrowEquiv ℤ).symm a) x‖ ∂unit):=
    (src_abs_sum k y Y).comp_injective (finTwoArrowEquiv ℤ).symm.injective
  simpa only [finTwoArrowEquiv_symm_apply] using E

theorem vproj_sum(k:ℕ)(y:ℝ)(Y:0 < y):Summable (fun a:ℤ×ℤ↦vproj k y Y a.1 a.2):=
  (vproj_norm_sum k y Y).of_norm_bounded (fun a↦norm_integral_le_integral_norm _)

theorem projection_group(k:ℕ)(y:ℝ)(Y:0 < y)(c:ℤ):
    projection k y c=∑'d:ℤ,vproj k y Y c d:=by
  have H(d:ℤ):Integrable (vsrc k y Y ![c,d]) unit:=src_int k y Y _
  have S:= (vproj_norm_sum k y Y).prod_factor c
  simp only [] at S
  have E(x:ℝ):osc k x*line y c x=∑'d:ℤ,vsrc k y Y ![c,d] x:=by
    unfold vsrc line periodize
    simp_rw [row_cell y x Y,tsum_mul_left]
  unfold projection vproj
  simp_rw [E]
  exact (integral_tsum_of_summable_integral_norm H S).symm

theorem projection_sum(k:ℕ)(y:ℝ)(Y:0 < y):Summable (projection k y):=by
  change Summable (fun c:ℤ↦projection k y c)
  simp_rw [projection_group k y Y]
  exact (vproj_sum k y Y).prod
theorem actual_theta_group(k:ℕ)(K:0 < k)(y:ℝ)(Y:0 < y):
    thetaMode k y Y=1/2*∑'c:ℤ,projection k y c:=by
  rw [actual_project k K y Y]
  have E:(∑'v:Lattice,∫x:ℝ,vsrc k y Y v x ∂unit)=∑'a:ℤ×ℤ,vproj k y Y a.1 a.2:=by
    unfold vproj
    have H:=(finTwoArrowEquiv ℤ).symm.tsum_eq (fun v:Lattice↦∫x:ℝ,vsrc k y Y v x ∂unit)
    simpa only [finTwoArrowEquiv_symm_apply] using H.symm
  rw [E,(vproj_sum k y Y).tsum_prod]
  simp_rw [projection_group k y Y]
theorem theta_positive(k:ℕ)(K:0 < k)(y:ℝ)(Y:0 < y):
    thetaMode k y Y=∑'p:ℕ+,projection k y (p:ℕ):=by
  rw [actual_theta_group k K y Y]
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun c↦projection_mirror k y c) (projection_sum k y Y),
    projection_zero k K y,zero_add]
  ring

def positiveOfNat:ℕ ↪ ℕ+:=⟨fun n↦⟨n+1,Nat.succ_pos n⟩,by
  intro m n E
  have H:=congrArg (fun p:ℕ+↦(p:ℕ)) E
  change m+1=n+1 at H
  omega⟩

def positiveFactors(k:ℕ)(_K:0 < k):Finset ℕ+:=
    ((Finset.range k).map positiveOfNat).filter (fun p↦(p:ℕ)∣k)

theorem factor_mem(k:ℕ)(K:0 < k)(p:ℕ+):
    p∈positiveFactors k K↔(p:ℕ)∣k:=by
  unfold positiveFactors
  rw [mem_filter]
  constructor
  · exact fun H↦H.2
  · intro H
    refine ⟨Finset.mem_map.mpr ⟨(p:ℕ)-1,Finset.mem_range.mpr ?_,?_⟩,H⟩
    · have L:=Nat.le_of_dvd K H
      have P:=p.pos
      omega
    · apply Subtype.ext
      change (p:ℕ)-1+1=(p:ℕ)
      have P:=p.pos
      omega

theorem finite_positive(k:ℕ)(K:0 < k)(y:ℝ)(Y:0 < y):
    thetaMode k y Y=∑p∈positiveFactors k K,sqrt y*schwinger (p:ℕ) (k/(p:ℕ):ℕ) (π*y):=by
  rw [theta_positive k K y Y,tsum_eq_sum (s:=positiveFactors k K)]
  · apply sum_congr rfl;intro p P
    rw [positive_projection k p K p.pos y Y,if_pos ((factor_mem k K p).1 P)]
  · intro p P
    rw [positive_projection k p K p.pos y Y,if_neg (fun H↦P ((factor_mem k K p).2 H))]

theorem positive_factor_pairs(k:ℕ)(K:0 < k)(F:ℕ→ℕ→ℝ):
    (∑p∈positiveFactors k K,F p (k/p))=∑a∈pairs k,F a.1 a.2:=by
  apply sum_bij (fun (p:ℕ+) _↦((p:ℕ),k/(p:ℕ)))
  · intro p P
    have H: (p:ℕ)∣k:=(factor_mem k K p).1 P
    have E:(p:ℕ)*(k/(p:ℕ))=k:=Nat.mul_div_cancel' H
    have Q:0 < k/(p:ℕ):=by by_contra! N;rw [Nat.le_zero.mp N,mul_zero] at E;omega
    exact all_pairs _ p.pos Q E
  · intro a A b B E
    apply Subtype.ext
    exact congrArg Prod.fst E
  · intro a A
    obtain ⟨P,Q,H⟩:=pair_mem A
    let p:ℕ+:=⟨a.1,P⟩
    have D:(p:ℕ)∣k:=⟨a.2,H.symm⟩
    refine ⟨p,(factor_mem k K p).2 D,?_⟩
    apply Prod.ext
    · rfl
    · change k/a.1=a.2
      rw [←H,Nat.mul_div_cancel_left _ P]
  · intro p P;rfl

/-- Actual original θ Fourier cosine coefficient at every positive
integer instanton charge. The corresponding conditional gauge
real sector (chiral plus antichiral) has twice this amplitude. -/
theorem full_rectangle_theta(k:ℕ)(K:0 < k)(y:ℝ)(Y:0 < y):
    exp (-2*k*(π*y))*sectorAmplitude k (π*y)=thetaMode k y Y:=by
  rw [finite_positive k K y Y,positive_factor_pairs k K (fun p q:ℕ↦sqrt y*schwinger p q (π*y))]
  unfold sectorAmplitude;rw [mul_sum]
  apply sum_congr rfl
  intro a A
  obtain ⟨P,Q,H⟩:=pair_mem A
  have E:(a.1:ℝ)*(a.2:ℝ)=k:=by exact_mod_cast H
  rw [←E,show -2*((a.1:ℝ)*(a.2:ℝ))*(π*y)= -2*(a.1:ℝ)*(a.2:ℝ)*(π*y) by ring,actual_rectangle_row (a.1:ℝ) (a.2:ℝ) (π*y) (by exact_mod_cast P) (by exact_mod_cast Q) (by positivity)]
  unfold pref
  rw [sqrt_mul pi_pos.le]
  field_simp [(sqrt_pos.2 pi_pos).ne']
#print axioms actual_theta_group
#print axioms full_rectangle_theta
end AdS5CFT4.Localization.RectangleBorel
