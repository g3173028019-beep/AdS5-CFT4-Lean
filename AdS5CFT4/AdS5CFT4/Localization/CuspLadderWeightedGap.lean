import AdS5CFT4.Localization.CuspLadderWeightedBase
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.LadderFinite
set_option maxHeartbeats 200000
theorem hardy_right(v:ℝ)(V:0 < v)(h h1:ℝ→ℝ)(D:∀ x,HasDerivAt h (h1 x) x)(Z:h 0=0)
    (A:IntegrableOn (wd (-v) h) (Ioi 0))(B:IntegrableOn (wd (-v) h1) (Ioi 0)):
    (∫x in Ioi 0,wd (-v) h x) ≤ (4/v^2)*(∫x in Ioi 0,wd (-v) h1 x):=by
  let j:=fun x=>-v*wd (-v) h x+2*(expWeight (-v) x*h x*h1 x)
  have J:IntegrableOn j (Ioi 0):=weighted_jet_integrable (-v) h h1 _ D A B
  have W:=fun x=>wd_jet (-v) h h1 D x
  have T:Tendsto (wd (-v) h) atTop (𝓝 0):=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a:=0) (fun x _=>W x) J A
  have E:(∫x in Ioi 0,j x)=0:=by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _=>W x) J T]
    simp [wd,Z]
  have L:=integral_mono J ((A.const_mul (-v/2)).add (B.const_mul (2/v))) (fun x=>by
    change -v*wd (-v) h x+2*(expWeight (-v) x*h x*h1 x) ≤ -v/2*wd (-v) h x+2/v*wd (-v) h1 x
    have U:=young_weighted V _ (h x) (h1 x) (exp_pos ((-v)*x)).le
    unfold wd expWeight
    linarith only [U])
  simp only [Pi.add_apply] at L
  rw [E,integral_add (A.const_mul _) (B.const_mul _),integral_const_mul,integral_const_mul] at L
  let U:ℝ:=∫x in Ioi 0,wd (-v) h x
  let W0:ℝ:=∫x in Ioi 0,wd (-v) h1 x
  have T:U*(v/2) ≤ (2/v)*W0:=by
    change 0 ≤ (-v/2)*U+(2/v)*W0 at L
    linarith only [L]
  have K:= (le_div_iff₀ (show 0 < v/2 by positivity)).2 T
  change U ≤ (4/v^2)*W0
  have H:(2/v)*W0/(v/2)=(4/v^2)*W0:=by
    field_simp [V.ne'];ring
  rwa [H] at K

theorem hardy_left(v:ℝ)(V:0 < v)(h h1:ℝ→ℝ)(D:∀ x,HasDerivAt h (h1 x) x)(Z:h 0=0)
    (A:IntegrableOn (wd v h) (Iic 0))(B:IntegrableOn (wd v h1) (Iic 0)):
    (∫x in Iic 0,wd v h x) ≤ (4/v^2)*(∫x in Iic 0,wd v h1 x):=by
  let j:=fun x=>v*wd v h x+2*(expWeight v x*h x*h1 x)
  have J:IntegrableOn j (Iic 0):=weighted_jet_integrable v h h1 _ D A B
  have W:=fun x=>wd_jet v h h1 D x
  have T:Tendsto (wd v h) atBot (𝓝 0):=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a:=0) (fun x _=>W x) J A
  have E:(∫x in Iic 0,j x)=0:=by
    rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _=>W x) J T]
    simp [wd,Z]
  have L:=integral_mono ((A.const_mul (v/2)).sub (B.const_mul (2/v))) J (fun x=>by
    change v/2*wd v h x-2/v*wd v h1 x ≤ v*wd v h x+2*(expWeight v x*h x*h1 x)
    have U:=young_weighted V _ (h x) (-(h1 x)) (exp_pos (v*x)).le
    unfold wd expWeight
    rw [neg_sq] at U
    linarith only [U])
  simp only [Pi.sub_apply] at L
  rw [E,integral_sub (A.const_mul _) (B.const_mul _),integral_const_mul,integral_const_mul] at L
  let U:ℝ:=∫x in Iic 0,wd v h x
  let W0:ℝ:=∫x in Iic 0,wd v h1 x
  have T:U*(v/2) ≤ (2/v)*W0:=by
    change v/2*U-(2/v)*W0 ≤ 0 at L
    linarith only [L]
  have K:= (le_div_iff₀ (show 0 < v/2 by positivity)).2 T
  change U ≤ (4/v^2)*W0
  have H:(2/v)*W0/(v/2)=(4/v^2)*W0:=by
    field_simp [V.ne'];ring
  rwa [H] at K

#print axioms hardy_right
#print axioms hardy_left
end AdS5CFT4.Localization.LadderFinite
