import AdS5CFT4.Moduli.D3OutgoingExistence

/-! Every regular normalized solution of the asymptotic amplitude
system equals its Volterra solution, even though the derivatives need
not extend to s=0. This permits coherent continuation of the
outgoing branch into the complete exterior, not just one annulus. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Outer
open Complex Real Set Filter MeasureTheory
open scoped Topology
structure IVP(a R:ℝ) where
  u:ℝ→V2
  ct:ContinuousOn u (Icc 0 1)
  zero:u 0=incomingData
  jet:∀t∈Ioo 0 1,HasDerivAt u (G a R t (u t)) t
def can {k R:ℝ}(hk:0<k)(a:ℝ)(hr:0<R)(h:2*cBound a R≤k):IVP a R where
  u:=unwind hk a hr h
  ct:=(unwind_ct hk a hr h).continuousOn
  zero:=unit_outgoing hk a hr h
  jet:=fun _ ht↦outgoing_jet hk a hr h ht
def natural (a R:ℝ)(hr:0<R):IVP a R:=
  can (k:=2*cBound a R+1) (by linarith [c_pos a hr]) a hr (by linarith)
def weighted {a R:ℝ}(D:IVP a R)(k:ℝ):Ban where
  toFun s:=Real.exp (-k*(s:ℝ)) • D.u s
  continuous_toFun:=by
    have w:Continuous (fun s:Seg↦Real.exp (-k*(s:ℝ))):=by fun_prop
    exact w.smul (continuousOn_iff_continuous_restrict.mp D.ct)
theorem to_weight {a R:ℝ}(D:IVP a R)(k:ℝ){t:ℝ}(ht:t∈Icc 0 1):
    integ k a R (weighted D k) t=G a R t (D.u t) :=by
  have eq:clip t=⟨t,ht⟩:=projIcc_of_mem _ ht
  rw [integ,lift,eq];change Real.exp (k*t) • G a R t (Real.exp (-k*t) • D.u t)=_
  rw [G_smul,smul_smul,←Real.exp_add,show k*t+-k*t=0 by ring,Real.exp_zero,one_smul]
theorem ivp_FTC {a R:ℝ}(hr:0<R)(D:IVP a R){s:ℝ}(hs:s∈Icc 0 1):
    D.u s=incomingData+∫t in 0..s,G a R t (D.u t) :=by
  have ii:=integ_int (k:=1) (by norm_num) a hr (weighted D 1) hs
  have int:IntervalIntegrable (fun t↦G a R t (D.u t)) volume 0 s:=by
    apply ii.congr
    rw [uIoc_of_le hs.1];intro t ht
    exact to_weight D _ ⟨ht.1.le,ht.2.trans hs.2⟩
  have ct:ContinuousOn D.u (Icc 0 s):=D.ct.mono (Icc_subset_Icc le_rfl hs.2)
  have eq:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 ct
    (fun t ht↦D.jet t ⟨ht.1,ht.2.trans_le hs.2⟩) int
  rw [D.zero] at eq;rw [eq];abel

theorem weighted_fixed {k R:ℝ}(hk:0<k)(a:ℝ)(hr:0<R)(D:IVP a R):
    aff hk a hr (weighted D k)=weighted D k :=by
  apply ContinuousMap.ext;intro s
  change Real.exp (-k*(s:ℝ)) • incomingData+Real.exp (-k*(s:ℝ)) •
    (∫t in 0..(s:ℝ),integ k a R (weighted D k) t) = Real.exp (-k*(s:ℝ)) • D.u s
  rw [←smul_add,ivp_FTC hr D s.property]
  congr 2;apply intervalIntegral.integral_congr;intro t ht
  rw [uIcc_of_le s.property.1] at ht
  exact to_weight D k ⟨ht.1,ht.2.trans s.property.2⟩

theorem ivp_unique {a R:ℝ}(hr:0<R)(D E:IVP a R){s:ℝ}(hs:s∈Icc 0 1):
    D.u s=E.u s :=by
  let k:=2*cBound a R+1
  have kp:0<k:=by dsimp [k];linarith [c_pos a hr]
  have h:2*cBound a R≤k:=by dsimp [k];linarith
  have f:=contract kp a hr h
  have eq:weighted D k = weighted E k :=(f.fixedPoint_unique (weighted_fixed kp a hr D)).trans
    (f.fixedPoint_unique (weighted_fixed kp a hr E)).symm
  have pts:=congrArg (fun Z:Ban↦Z (⟨s,hs⟩:Seg)) eq
  change Real.exp (-k*s) • D.u s=Real.exp (-k*s) • E.u s at pts
  exact (smul_right_injective V2 (Real.exp_ne_zero _)) pts

#print axioms ivp_unique
end AdS5CFT4.Moduli.Absorb.Outer
