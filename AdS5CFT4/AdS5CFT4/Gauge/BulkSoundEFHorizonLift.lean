import AdS5CFT4.Gauge.BulkSoundEFMasterProfile
/-! One-sided C¹ regularity follows from the actual EF Einstein
constraints and master matching on an exterior neighborhood, not
an independently assumed regular reconstruction ODE. The remaining
global issue is the UV-selected gauge lift itself (and C² regularity).
-/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.EF
open Complex Filter Set
open scoped Topology

def pack(Y:V):Jet:=tracefree (Y 0) (Y 1) (Y 2)

theorem actual_masterEF_deriv {r:ℝ}(rn:r≠0)(s p:ℂ){Y:ℝ→V}{d:V}
    (D:HasDerivAt Y d r):
    HasDerivAt (fun t:ℝ=>masterEF s p t (pack (Y t)))
      (masterDerivative s p r (pack (Y r)) (pack d)) r:=by
  have N:(r:ℂ)≠0:=ofReal_ne_zero.mpr rn
  have U:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=(hasDerivAt_id' r).ofReal_comp
  have Q:HasDerivAt (fun t:ℝ=>p^2*(1+1/(t:ℂ)^4)-3*s^2) (-4*p^2/(r:ℂ)^5) r:=by
    let V:=((hasDerivAt_const r (1:ℂ)).fun_div (U.pow 4) (pow_ne_zero _ N)).const_add 1
    apply ((V.const_mul (p^2)).sub_const (3*s^2)).congr_deriv
    field_simp [N]
    ring
  have P:=hasDerivAt_pi.mp D
  unfold masterEF masterDerivative pack tracefree
  dsimp only
  apply (((P 0).const_mul (-2*p^2)).fun_add ((P 1).const_mul (4*s*p)) |>.fun_add
    (Q.fun_mul (P 2))).congr_deriv
  ring

def MatchedExterior(c q:ℂ)(R:ℝ)(Y:ℝ→V):Prop:=
  ∃ U:ℝ→V, (∀r∈Ioo (1:ℝ) R,masterEF (sPar c q) (pPar q) r (pack (Y r))=efMaster c q r) ∧
    ∀r∈Ioo (1:ℝ) R,HasDerivAt Y (U r) r ∧ ∃ W:V,HasDerivAt U W r∧
      ein r (sPar c q) (pPar q) (pack (Y r)) (pack (U r)) (pack W) 2 2=0 ∧
      ein r (sPar c q) (pPar q) (pack (Y r)) (pack (U r)) (pack W) 3 3=0 ∧
      ein r (sPar c q) (pPar q) (pack (Y r)) (pack (U r)) (pack W) 0 2=0 ∧
      ein r (sPar c q) (pPar q) (pack (Y r)) (pack (U r)) (pack W) 1 2=0

theorem actual_exterior_horizon_C1 {c q:ℂ}{R:ℝ}(rp:1<R)
    (hn:(recoverMatrix 1 (sPar c q) (pPar q)).det≠0)
    {Y:ℝ→V}(sol:MatchedExterior c q R Y):
    ∃ Y1:V,Tendsto Y (𝓝[>] 1) (𝓝 Y1)∧
      Tendsto (fun r=>deriv Y r) (𝓝[>] 1)
        (𝓝 (slope 1 (sPar c q) (pPar q) (efMasterD c q 1) Y1))∧
      HasDerivWithinAt (fun r=>if r=1 then Y1 else Y r)
        (slope 1 (sPar c q) (pPar q) (efMasterD c q 1) Y1) (Ici 1) 1:=by
  obtain ⟨U,match,rows⟩:=sol
  obtain ⟨δ,dp,nondeg⟩:=recovery_det_on_horizon_neighborhood hn
  let R0:=min (1+δ) ((R+1)/2)
  have R0p:1<R0:=lt_min (by linarith) (by linarith)
  have R0R:R0<R:=(min_le_right _ _).trans_lt (by linarith)
  apply actual_EF_matching_C1 hn R0p
  intro r hr
  have it:r∈Ioo (1:ℝ) R:=⟨hr.1,hr.2.trans_lt R0R⟩
  have rt:0<r:=zero_lt_one.trans hr.1
  obtain ⟨du,W,dw,sp,tr,vz,rz⟩:=rows r it
  have eq:(fun t:ℝ=>masterEF (sPar c q) (pPar q) t (pack (Y t)))=ᶠ[𝓝 r] efMaster c q:=by
    filter_upwards [Ioo_mem_nhds it.1 it.2] with t ht
    exact match t ht
  have dm:masterDerivative (sPar c q) (pPar q) r (pack (Y r)) (pack (U r))=efMasterD c q r:=
    ((actual_masterEF_deriv rt.ne' (sPar c q) (pPar q) du).congr_of_eventuallyEq eq.symm).unique
      (actual_EF_master_jet rt c q)
  have C:recoverMatrix r (sPar c q) (pPar q)*ᵥU r=
      recoverSource r (sPar c q) (pPar q) (pack (Y r)) (efMasterD c q r):=by
    have E:=actual_recovery_rows (Complex.ofReal_ne_zero.mpr rt.ne') (sPar c q) (pPar q)
      (Y r 0) (Y r 1) (Y r 2) (U r 0) (U r 1) (U r 2) (W 0) (W 1) (W 2)
      (efMasterD c q r) sp tr vz rz dm
    convert E using 2
    ext i;fin_cases i <;>rfl
  have N:(recoverMatrix r (sPar c q) (pPar q)).det≠0:=
    nondeg r ⟨hr.1.le,hr.2.trans (min_le_left _ _)⟩
  apply du.congr_deriv
  have E:=actual_slope_solve N (Y r 0) (Y r 1) (Y r 2) (efMasterD c q r) (U r) C
  convert E using 2
  ext i;fin_cases i <;>rfl

#print axioms actual_masterEF_deriv
#print axioms actual_exterior_horizon_C1
end AdS5CFT4.Gauge.BulkSound.EF
