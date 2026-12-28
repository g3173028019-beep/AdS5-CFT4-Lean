import AdS5CFT4.Gauge.CartanChiralResponse
/-! Independent oriented exterior-Maxwell check in the selected STU
chart. The star is the original volume weight times the twice-raised
two-form evaluated on each ascending complementary pair. For the
homogeneous fields, only radial derivatives survive in d*. Keep all
five independent four-form components. The response is exactly
d(X₁⁻² *F¹) + F²∧F³=0 in the orientation used in the original CS action. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanChiral
open Real Set Filter AdS5CFT4.Moduli.STU
open scoped Topology
def star023 (U V W χ:ℝ) (F:Two):ℝ:=rawWeight U V W χ*raiseTwo U V W F 1 4
def star024 (U V W χ:ℝ) (F:Two):ℝ:= -rawWeight U V W χ*raiseTwo U V W F 1 3
def star034 (U V W χ:ℝ) (F:Two):ℝ:=rawWeight U V W χ*raiseTwo U V W F 1 2
def star234 (U V W χ:ℝ) (F:Two):ℝ:=rawWeight U V W χ*raiseTwo U V W F 0 1
/-- All independent four-form slots, indexed by the omitted coordinate.
The omitted-r slot vanishes because all original field components are
translation invariant in the four boundary directions. d*_{0123}
is −∂_r *_{023}, and similarly for the other radial slots. -/
def dStar (U V W χ:ℝ→ℝ) (F:ℝ→Two) (r:ℝ) (i:Idx):ℝ:=
  if i=0 then deriv (fun t=>star234 (U t) (V t) (W t) (χ t) (F t)) r
  else if i=1 then 0
  else if i=2 then -deriv (fun t=>star034 (U t) (V t) (W t) (χ t) (F t)) r
  else if i=3 then -deriv (fun t=>star024 (U t) (V t) (W t) (χ t) (F t)) r
  else -deriv (fun t=>star023 (U t) (V t) (W t) (χ t) (F t)) r
def wedgeSlots (F G:Two) (i:Idx):ℝ:=
  if i=0 then wedge4 F G 1 2 3 4 else if i=1 then wedge4 F G 0 2 3 4
  else if i=2 then wedge4 F G 0 1 3 4 else if i=3 then wedge4 F G 0 1 2 4
  else wedge4 F G 0 1 2 3
theorem actual_response_star (U V W χ p:ℝ):
    star023 U V W χ (responseForm p 0)=radialK U V W χ*p ∧
    star024 U V W χ (responseForm p 0)=0 ∧
    star034 U V W χ (responseForm p 0)=0 ∧
    star234 U V W χ (responseForm p 0)=0:=by
  simp [star023,star024,star034,star234,raiseTwo_actual,diagInv,responseForm,ePair,radialK]
  ring
theorem actual_response_dStar (U V W χ p:ℝ→ℝ) (r:ℝ) (i:Idx):
    dStar U V W χ (fun t=>responseForm (p t) 0) r i=
      if i=4 then -deriv (fun t=>radialK (U t) (V t) (W t) (χ t)*p t) r else 0:=by
  unfold dStar
  simp_rw [(actual_response_star ..).1,(actual_response_star ..).2.1,
    (actual_response_star ..).2.2.1,(actual_response_star ..).2.2.2]
  fin_cases i <;>norm_num
theorem mixed_source_slots (e B:ℝ) (i:Idx):
    wedgeSlots (electricForm e) (magneticForm B) i=if i=4 then -e*B else 0:=by
  fin_cases i <;>norm_num [wedgeSlots,wedge4,electricForm,magneticForm,ePair]
theorem electric_star_components (U V W χ e:ℝ):
    star023 U V W χ (electricForm e)=0 ∧ star024 U V W χ (electricForm e)=0 ∧
    star034 U V W χ (electricForm e)=0 ∧
    star234 U V W χ (electricForm e)=exp (-U-V+3*W-2*χ)*e:=by
  simp [star023,star024,star034,star234,raiseTwo_actual,diagInv,electricForm,ePair,rawWeight,volume]
  have A:exp (U+V+3*W)*exp (-2*χ)*exp (-2*U)*exp (-2*V)=exp (-U-V+3*W-2*χ):=by
    rw [←exp_add,←exp_add,←exp_add];congr 1;ring
  ring_nf at A ⊢
  rw [←A]
  ring
theorem electric_star_STU {L r:ℝ} (lp:0<L) (rp:0<r) {Q:Charge} (qp:∀i,0≤Q i) (M:ℝ) (i:Fin 3):
    star234 (U Q M L r) (V Q M L r) (W Q L r) (lX Q i r) (electricForm (ED Q M L r i))=
      2*sqrt (M*Q i)/L^4:=by
  rw [(electric_star_components ..).2.2.2,flux_factor lp rp qp]
  unfold ED w
  field_simp [lp.ne',rp.ne',(Bpos rp qp i).ne'] <;>ring
theorem electric_dStar_closed {L r:ℝ} (lp:0<L) (rp:0<r) {Q:Charge} (qp:∀i,0≤Q i) (M:ℝ) (i:Fin 3) (k:Idx):
    dStar (U Q M L) (V Q M L) (W Q L) (lX Q i) (fun t=>electricForm (ED Q M L t i)) r k=0:=by
  have E:(fun t=>star234 (U Q M L t) (V Q M L t) (W Q L t) (lX Q i t) (electricForm (ED Q M L t i)))
      =ᶠ[𝓝 r] (fun _=>2*sqrt (M*Q i)/L^4):=by
    filter_upwards [eventually_gt_nhds rp] with t ht
    exact electric_star_STU lp ht qp M i
  unfold dStar
  simp_rw [(electric_star_components ..).1,(electric_star_components ..).2.1,(electric_star_components ..).2.2.1]
  fin_cases k <;>norm_num [E.deriv_eq]
theorem magnetic_star_closed (U V W χ:ℝ→ℝ) (B r:ℝ) (i:Idx):
    dStar U V W χ (fun _=>magneticForm B) r i=0:=by
  have H1(t:ℝ):star023 (U t) (V t) (W t) (χ t) (magneticForm B)=0:=by
    simp [star023,raiseTwo_actual,diagInv,magneticForm,ePair]
  have H2(t:ℝ):star024 (U t) (V t) (W t) (χ t) (magneticForm B)=0:=by
    simp [star024,raiseTwo_actual,diagInv,magneticForm,ePair]
  have H3(t:ℝ):star034 (U t) (V t) (W t) (χ t) (magneticForm B)=0:=by
    simp [star034,raiseTwo_actual,diagInv,magneticForm,ePair]
  have H4(t:ℝ):star234 (U t) (V t) (W t) (χ t) (magneticForm B)=0:=by
    simp [star234,raiseTwo_actual,diagInv,magneticForm,ePair]
  unfold dStar
  simp_rw [H1,H2,H3,H4]
  split_ifs <;>simp
theorem response_electric_wedge_zero (p e:ℝ) (i:Idx):
    wedgeSlots (responseForm p 0) (electricForm e) i=0:=by
  fin_cases i <;>norm_num [wedgeSlots,wedge4,responseForm,electricForm,ePair]
theorem response_magnetic_wedge_second_order (η p B:ℝ) (i:Idx):
    wedgeSlots (responseForm (η*p) 0) (magneticForm (η*B)) i=
      η^2*wedgeSlots (responseForm p 0) (magneticForm B) i:=by
  fin_cases i <;>norm_num [wedgeSlots,wedge4,responseForm,magneticForm,ePair] <;>ring
theorem original_response_Maxwell_form {L H q B r:ℝ} (lp:0<L) (hp:0<H) (qp:0≤q) (hr:H<r) (i:Idx):
    dStar (U (singleQ q) (singleM H q) L) (V (singleQ q) (singleM H q) L)
      (W (singleQ q) L) (lX (singleQ q) 0) (fun t=>responseForm (deriv (responsePotential L H q B) t) 0) r i+
      wedgeSlots (electricForm (ED (singleQ q) (singleM H q) L r 1)) (magneticForm B) i=0:=by
  rw [actual_response_dStar,mixed_source_slots]
  by_cases E:i=4
  · simp [E]
    have H:deriv (originalRadialP L H q B) r= -B*ED (singleQ q) (singleM H q) L r 1:=
      (original_CME_Maxwell lp hp qp hr).1.deriv
    unfold originalRadialP at H
    rw [H];ring
  · simp [E]
#print axioms electric_dStar_closed
#print axioms actual_response_dStar
#print axioms response_magnetic_wedge_second_order
#print axioms original_response_Maxwell_form
end AdS5CFT4.Gauge.CartanChiral
