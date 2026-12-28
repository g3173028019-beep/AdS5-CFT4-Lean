import AdS5CFT4.Gauge.ThermalDilatinoBoost
/-! Actual regular ingoing orthonormal frame on neutral AdS5 black
D3. Index 0 is r, indices 1,2,3 spatial, index 4 is v. No
singular static tetrad is evaluated at the horizon. -/
noncomputable section
namespace AdS5CFT4.Gauge.DilatinoPole
open Real Matrix
open RNDirac (Ix eta gamma)
open AdS5CFT4.Moduli.Black (lapse lapseD lapse_derivative)
def a(f:ℝ):ℝ:=(1+f)/2
def b(f:ℝ):ℝ:=(1-f)/2
def frame(L f r:ℝ)(i μ:Ix):ℝ:=
  if i=0 then if μ=0 then 1 else if μ=4 then b f else 0
  else if i=4 then if μ=0 then -1 else if μ=4 then a f else 0
  else if i=μ then r/L else 0
def invFrame(L f r:ℝ)(i μ:Ix):ℝ:=
  if i=0 then if μ=0 then a f else if μ=4 then 1 else 0
  else if i=4 then if μ=0 then -b f else if μ=4 then 1 else 0
  else if i=μ then L/r else 0
def metric(L f r:ℝ)(μ ν:Ix):ℝ:=∑i:Ix,eta i*frame L f r i μ*frame L f r i ν
theorem actual_EF_metric(L f r:ℝ)(u v:Ix→ℝ):
    (∑μ:Ix,∑ν:Ix,u μ*metric L f r μ ν*v ν)=
      u 0*v 4+u 4*v 0-f*u 4*v 4+(r/L)^2*(u 1*v 1+u 2*v 2+u 3*v 3):=by
  norm_num [metric,frame,eta,a,b,Fin.sum_univ_succ]
  ring
theorem actual_dual {L r:ℝ}(hl:0<L)(hr:0<r)(f:ℝ)(i j:Ix):
    (∑μ:Ix,invFrame L f r i μ*frame L f r j μ)=(if i=j then 1 else 0):=by
  fin_cases i <;>fin_cases j <;>
    norm_num [frame,invFrame,a,b,Fin.sum_univ_succ] <;>
    field_simp [hl.ne',hr.ne'] <;>ring

def de(L D:ℝ)(ν i μ:Ix):ℝ:=
  if ν≠0 then 0 else if i=0 then if μ=4 then -D/2 else 0
  else if i=4 then if μ=4 then D/2 else 0
  else if i=μ then 1/L else 0
theorem actual_frame_jet (L H:ℝ){r:ℝ}(hr:0<r)(i μ:Ix):
    HasDerivAt (fun t=>frame L (lapse L H t) t i μ)
      (de L (lapseD L H r) 0 i μ) r:=by
  unfold frame de
  have D:=lapse_derivative L H hr
  by_cases hi:i=0
  · subst i
    by_cases m:μ=0
    · subst μ;simpa using hasDerivAt_const r (1:ℝ)
    · by_cases t:μ=4
      · subst μ;simpa [b] using ((D.const_sub 1).div_const 2)
      · simp [m,t];exact hasDerivAt_const _ _
  · by_cases ht:i=4
    · subst i
      by_cases m:μ=0
      · subst μ;simpa using hasDerivAt_const r (-1:ℝ)
      · by_cases t:μ=4
        · subst μ;simpa [a] using ((D.const_add 1).div_const 2)
        · simp [m,t];exact hasDerivAt_const _ _
    · by_cases h:i=μ
      · subst μ;simp [hi,ht];simpa using ((hasDerivAt_id' r).div_const L)
      · simp [hi,ht,h];exact hasDerivAt_const _ _

/-- Real lower-Lorentz pair connection. -/
def conn(L f D:ℝ)(μ i j:Ix):ℝ:=
  if μ=4 then
    if i=4 ∧ j=0 then -D/2 else if i=0 ∧ j=4 then D/2 else 0
  else if μ=0 then 0
  else if i=μ ∧ j=0 then a f/L
  else if i=0 ∧ j=μ then -a f/L
  else if i=μ ∧ j=4 then -b f/L
  else if i=4 ∧ j=μ then b f/L else 0
theorem actual_antisymmetric (L f D:ℝ)(μ i j:Ix):
    conn L f D μ i j + conn L f D μ j i=0:=by
  fin_cases μ <;>fin_cases i <;>fin_cases j <;>
    norm_num [conn] <;>ring
theorem actual_torsion {L:ℝ}(hl:0<L)(f r D:ℝ)(ν i μ:Ix):
    de L D ν i μ-de L D μ i ν+
      ∑j:Ix,eta i*(conn L f D ν i j*frame L f r j μ-
        conn L f D μ i j*frame L f r j ν)=0:=by
  fin_cases ν <;>fin_cases i <;>fin_cases μ <;>
    norm_num [de,conn,frame,eta,a,b,Fin.sum_univ_succ] <;>
    field_simp [hl.ne'] <;>ring
#print axioms actual_EF_metric
#print axioms actual_dual
#print axioms actual_frame_jet
#print axioms actual_torsion
end AdS5CFT4.Gauge.DilatinoPole
