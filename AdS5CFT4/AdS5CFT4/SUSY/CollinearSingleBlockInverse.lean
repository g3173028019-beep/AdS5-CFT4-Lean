import AdS5CFT4.SUSY.CollinearVisiblePrimaryShell
/-! Single-primary specialization of the new actual angular inverse:
any nonnegative overall amplitude can be scaled before summing, and
the true angular coefficient at E=dim+n is exactly amp*B_{n,j}/(j+1).
This will compare independently measured normalized expansions of the
same literal Dolan--Osborn wave. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearVisible
open Real Set Filter PositiveLightcone PositiveCrossing
open scoped Topology Classical

def scalePrimary(d:PrimaryDatum)(u:ℝ)(U:0≤u):PrimaryDatum:=
  {d with amplitude:=u*d.amplitude
          amp_nonneg:=mul_nonneg U d.amp_nonneg}

lemma actual_scale_primary_cell(d:PrimaryDatum)(u:ℝ)(U:0≤u)(x y:ℝ)(p:InnerCell):
    lcCell (primaryMode (scalePrimary d u U)) x y p=u*lcCell (primaryMode d) x y p:=by
  unfold lcCell primaryMode scalePrimary
  dsimp only
  split_ifs <;> ring

lemma actual_scale_primary_summable(d:PrimaryDatum)(u:ℝ)(U:0≤u)(S:InteriorSummable (primaryMode d)):
    InteriorSummable (primaryMode (scalePrimary d u U)):=by
  intro x X y Y
  exact ((S x X y Y).mul_left u).congr (fun p=>(actual_scale_primary_cell d u U x y p).symm)

lemma actual_scale_primary_block(d:PrimaryDatum)(u:ℝ)(U:0≤u)(x y:ℝ):
    primaryBlock (scalePrimary d u U) x y=u*primaryBlock d x y:=by
  unfold primaryBlock lcSum
  simp_rw [actual_scale_primary_cell]
  rw [tsum_mul_left]

def unitErase(α:Type*):Unit×α≃α where
  toFun p:=p.2
  invFun x:=((),x)
  left_inv p:=by cases p with | mk u x=>cases u;rfl
  right_inv _:=rfl

def onePrimary(d:PrimaryDatum):Unit→PrimaryDatum:=fun _=>d

lemma actual_onePrimary_summable(d:PrimaryDatum)(S:InteriorSummable (primaryMode d)):
    InteriorSummable (allModes (onePrimary d)):=by
  intro x X y Y
  exact (unitErase InnerCell).summable_iff.mpr (S x X y Y)

lemma actual_onePrimary_block(d:PrimaryDatum)(x y:ℝ):
    lcSum (allModes (onePrimary d)) x y=primaryBlock d x y:=by
  unfold lcSum primaryBlock
  exact (unitErase InnerCell).tsum_eq (lcCell (primaryMode d) x y)

theorem actual_onePrimary_angular(d:PrimaryDatum)(S:InteriorSummable (primaryMode d))(n j:ℕ):
    angularShellMass (onePrimary d) (d.dim+(n:ℝ)) j=d.amplitude*d.B n j/(j+1:ℝ):=by
  rw [actual_angularShell_pair_read _ (actual_onePrimary_summable d S)]
  have H:(fun p:Unit×ℕ=>if (onePrimary d p.1).dim+(p.2:ℝ)=d.dim+(n:ℝ) then
    (onePrimary d p.1).amplitude*(onePrimary d p.1).B p.2 j/(j+1:ℝ) else 0)=
      (fun p:Unit×ℕ=>if p.2=n then d.amplitude*d.B p.2 j/(j+1:ℝ) else 0):=by
    funext p
    simp [onePrimary]
  rw [H]
  have E: (∑'p:Unit×ℕ,if p.2=n then d.amplitude*d.B p.2 j/(j+1:ℝ) else 0)=
      ∑'m:ℕ,if m=n then d.amplitude*d.B m j/(j+1:ℝ) else 0:=
    (unitErase ℕ).tsum_eq (fun m=>if m=n then d.amplitude*d.B m j/(j+1:ℝ) else 0)
  rw [E,tsum_eq_single n]
  · simp
  · intro m M;simp [M]

/-- Shape proportionality of measured ordinary blocks determines all
their measured individual descendant coefficients; the dimensions
are genuinely the same. -/
theorem actual_single_block_coefficients(d e:PrimaryDatum)(L:d.dim=e.dim)
    (S:InteriorSummable (primaryMode d))(T:InteriorSummable (primaryMode e))
    (H:∀x∈UnitOpen,∀y∈UnitOpen,x<y→primaryBlock d x y=primaryBlock e x y):
    ∀n j,d.amplitude*d.B n j=e.amplitude*e.B n j:=by
  have E(n m:ℕ):lcSum (allModes (onePrimary d)) (sampleX n m) (sampleA m)=
      lcSum (allModes (onePrimary e)) (sampleX n m) (sampleA m):=by
    rw [actual_onePrimary_block,actual_onePrimary_block]
    obtain ⟨B,BA,P⟩:=actual_sample_endpoint_wedge n m
    apply H _ (actual_sampleX_unit _ _) _ (actual_sampleA_unit _)
    exact (P.2.trans_le (radial_le_source B)).trans BA
  have J:=actual_joint_radial_mode_inverse (allModes (onePrimary d)) (allModes (onePrimary e))
    (physical_modes_positive _) (physical_modes_positive _) (physical_modes_twist _) (physical_modes_twist _)
    (actual_onePrimary_summable d S) (actual_onePrimary_summable e T) E
  have K:∀l r,rawModeGroup (allModes (onePrimary d)) l r=rawModeGroup (allModes (onePrimary e)) l r:=by
    intro l r
    by_cases P:0<l ∧ 0<r
    · have M:=J l r P.1 P.2
      rw [actual_mode_group_normalization,actual_mode_group_normalization] at M
      exact mul_left_cancel₀ (show leftRef^l*rightRef^r≠0 by unfold leftRef rightRef;positivity) M
    · rw [actual_raw_mode_group_outside _ (physical_modes_twist _) _ _ P,
        actual_raw_mode_group_outside _ (physical_modes_twist _) _ _ P]
  have F:=actual_visible_angular_shell_inverse _ _ (actual_onePrimary_summable d S) (actual_onePrimary_summable e T) K
  intro n j
  have M:=F (d.dim+(n:ℝ)) j
  rw [actual_onePrimary_angular d S n j,L,actual_onePrimary_angular e T n j] at M
  exact (div_left_inj' (by positivity:(j+1:ℝ)≠0)).mp M

#print axioms actual_single_block_coefficients
end AdS5CFT4.SUSY.CollinearVisible
