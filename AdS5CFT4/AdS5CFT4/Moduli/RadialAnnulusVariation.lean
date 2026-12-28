import AdS5CFT4.Moduli.RadialAnnulusTransform
/-! Actual finite interval variational minimum of the original
scalar action after the checked local subtraction. The negative
mass window above BF does not destroy convexity at fixed wall
values: derivative energy remains nonnegative after subtraction. -/
noncomputable section
namespace AdS5CFT4.Moduli.RadialAnnulus
open Real Set MeasureTheory
open scoped Topology Interval

def Profile.diff(V W:Profile):Profile where
  val:=fun s=>V.val s-W.val s
  d:=fun s=>V.d s-W.d s
  jet:=fun s=>(V.jet s).sub (W.jet s)
  dc:=V.dc.sub W.dc

theorem density_cont(nu q:ℝ)(V:Profile):Continuous (flatDensity nu q V):=by
  unfold flatDensity potential
  exact (V.dc.pow 2).add ((continuous_const.add ((continuous_exp.comp
    (continuous_id.const_mul _)).const_mul _)).mul (V.cont.pow 2))

structure Solution(nu q:ℝ) extends Profile where
  second:∀s,HasDerivAt d (potential nu q s*val s) s

theorem actual_solution_boundary {nu q:ℝ}(F:Solution nu q)(a b:ℝ):
    subtractedAction nu q a b F.toProfile=F.val b*F.d b-F.val a*F.d a:=by
  have J(s:ℝ):HasDerivAt (fun x=>F.val x*F.d x) (flatDensity nu q F.toProfile s) s:=by
    apply ((F.jet s).mul (F.second s)).congr_deriv
    unfold flatDensity
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>J s)
    ((density_cont nu q F.toProfile).intervalIntegrable _ _)

def mixedDensity(nu q:ℝ)(V W:Profile)(s:ℝ):ℝ:=V.d s*W.d s+potential nu q s*V.val s*W.val s

theorem mixed_cont(nu q:ℝ)(V W:Profile):Continuous (mixedDensity nu q V W):=by
  unfold mixedDensity potential
  exact (V.dc.mul W.dc).add (((continuous_const.add ((continuous_exp.comp
    (continuous_id.const_mul _)).const_mul _)).mul V.cont).mul W.cont)

theorem true_mixed_boundary {nu q:ℝ}(F:Solution nu q)(W:Profile)(a b:ℝ):
    (∫s in a..b,mixedDensity nu q F.toProfile W s)=F.d b*W.val b-F.d a*W.val a:=by
  have J(s:ℝ):HasDerivAt (fun x=>F.d x*W.val x) (mixedDensity nu q F.toProfile W s) s:=by
    apply ((F.second s).mul (W.jet s)).congr_deriv
    unfold mixedDensity;ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>J s)
    ((mixed_cont nu q F.toProfile W).intervalIntegrable _ _)

theorem actual_variation_energy {nu q:ℝ}(F:Solution nu q)(W:Profile)(a b:ℝ):
    subtractedAction nu q a b W-subtractedAction nu q a b F.toProfile=
     subtractedAction nu q a b (W.diff F.toProfile)+
       2*(F.d b*(W.val b-F.val b)-F.d a*(W.val a-F.val a)):=by
  have H(s:ℝ):flatDensity nu q W s=flatDensity nu q F.toProfile s+
    flatDensity nu q (W.diff F.toProfile) s+2*mixedDensity nu q F.toProfile (W.diff F.toProfile) s:=by
    unfold flatDensity mixedDensity Profile.diff
    dsimp
    ring
  unfold subtractedAction
  simp_rw [H]
  have C:Continuous (fun s=>flatDensity nu q F.toProfile s+flatDensity nu q (W.diff F.toProfile) s):=
    (density_cont nu q F.toProfile).add (density_cont nu q (W.diff F.toProfile))
  have D:Continuous (fun s=>2*mixedDensity nu q F.toProfile (W.diff F.toProfile) s):=
    (mixed_cont nu q F.toProfile (W.diff F.toProfile)).const_mul 2
  rw [intervalIntegral.integral_add (C.intervalIntegrable a b) (D.intervalIntegrable a b),
    intervalIntegral.integral_add ((density_cont nu q F.toProfile).intervalIntegrable _ _)
    ((density_cont nu q (W.diff F.toProfile)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,true_mixed_boundary]
  dsimp [Profile.diff]
  ring

theorem actual_minimum {nu q a b:ℝ}(qp:0≤q)(ab:a≤b)(F:Solution nu q)(W:Profile)
    (wa:W.val a=F.val a)(wb:W.val b=F.val b):
    subtractedAction nu q a b F.toProfile≤subtractedAction nu q a b W:=by
  have J:=actual_variation_energy F W a b
  simp only [wa,wb,sub_self,mul_zero,sub_zero,zero_sub,add_zero] at J
  linarith [subtracted_nonnegative qp ab nu (W.diff F.toProfile)]

theorem strict_minimum_interior {nu q a b:ℝ}(qp:0≤q)(ab:a<b)(F:Solution nu q)(W:Profile)
    (wa:W.val a=F.val a)(wb:W.val b=F.val b)
    {s:ℝ}(hs:s∈Ioo a b)(hn:W.d s≠F.d s):
    subtractedAction nu q a b F.toProfile<subtractedAction nu q a b W:=by
  have J:=actual_variation_energy F W a b
  simp only [wa,wb,sub_self,mul_zero,sub_zero,zero_sub,add_zero] at J
  have P:0<subtractedAction nu q a b (W.diff F.toProfile):=by
    unfold subtractedAction
    apply intervalIntegral.integral_pos ab (density_cont nu q (W.diff F.toProfile)).continuousOn
    · intro t _
      unfold flatDensity potential
      positivity
    · refine ⟨s,Ioo_subset_Icc_self hs,?_⟩
      unfold flatDensity potential Profile.diff
      dsimp
      have hn':W.d s-F.d s≠0:=sub_ne_zero.mpr hn
      positivity
  linarith

#print axioms actual_solution_boundary
#print axioms actual_variation_energy
#print axioms actual_minimum
#print axioms strict_minimum_interior
end AdS5CFT4.Moduli.RadialAnnulus
