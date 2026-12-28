import AdS5CFT4.Moduli.KKWeylPrimaryChar
/-! Ordinary thermal positive boson/fermion spectrum from the
same literal 21 IIB KK rows, including physical massless null
subtractions. The crucial field parity (integer vs half-integer
global energy) is read from the rows, not assigned to the
desired character. Ordinary unsigned spectrum is the signed
character at -y and it retains positive physical occupancy. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKThermal
open Real AdS5CFT4.Moduli.KKWeyl
def unsignedWeight(p:ℕ)(r:Row)(d e:ℕ):ℝ:=((multiplicity p r*(d:ℚ)*(e:ℚ)):ℝ)
def unsignedRow(p:ℕ)(y:ℝ)(r:Row):ℝ:=
    unsignedWeight p r r.dL r.dR*y^r.shiftHalf-
    if p=2 ∧ r.gaugeAtTwo=true then
      unsignedWeight p r (r.dL-1) (r.dR-1)*y^(r.shiftHalf+2) else 0
def bosonRow(p:ℕ)(y:ℝ)(r:Row):ℝ:=if (r.dL+r.dR)%2=0 then unsignedRow p y r else 0
def fermionRow(p:ℕ)(y:ℝ)(r:Row):ℝ:=if (r.dL+r.dR)%2=0 then 0 else unsignedRow p y r
def bosonChar(p:ℕ)(y:ℝ):ℝ:=((rowsAt p).map (bosonRow p y)).sum
def fermionChar(p:ℕ)(y:ℝ):ℝ:=((rowsAt p).map (fermionRow p y)).sum
theorem row_parity {p:ℕ}{r:Row}(hr:r∈rowsAt p):
    (r.dL+r.dR+r.shiftHalf)%2=0:=by
  have M:r∈fromTwo++fromThree++fromFour:=by
    unfold rowsAt at hr
    split at hr
    · simp at hr
    split at hr
    · exact List.mem_append_left _ (List.mem_append_left _ hr)
    split at hr
    · exact List.mem_append_left _ hr
    · exact hr
  simp [fromTwo,fromThree,fromFour] at M
  rcases M with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>subst r <;>decide
theorem weight_sign(p:ℕ)(r:Row)(d e:ℕ):
    signedWeight p r d e=((-1:ℝ)^(d+e))*unsignedWeight p r d e:=by
  unfold signedWeight unsignedWeight spinTrace
  push_cast
  ring
theorem parity_power {n:ℕ}(h:n%2=0):(-1:ℝ)^n=1:=by
  have E:n=2*(n/2):=by omega
  conv_lhs=>rw [E,pow_mul] 
  norm_num
theorem actual_negative_row {p:ℕ}(y:ℝ){r:Row}(hr:r∈rowsAt p):
    primaryRow p (-y) r=unsignedRow p y r:=by
  have E:=admissible hr
  have H:=row_parity hr
  have A:(-1:ℝ)^(r.dL+r.dR)*(-1)^r.shiftHalf=1:=by rw [←pow_add,parity_power H]
  have B:(-1:ℝ)^(r.dL-1+(r.dR-1))*(-1)^(r.shiftHalf+2)=1:=by
    rw [←pow_add,show r.dL-1+(r.dR-1)+(r.shiftHalf+2)=r.dL+r.dR+r.shiftHalf by omega,parity_power H]
  have nPow:∀k:ℕ,(-y)^k=(-1:ℝ)^k*y^k:=by intro k;rw [←mul_pow,neg_one_mul]
  have P:signedWeight p r r.dL r.dR*(-y)^r.shiftHalf=unsignedWeight p r r.dL r.dR*y^r.shiftHalf:=by
    rw [weight_sign,nPow]
    linear_combination (unsignedWeight p r r.dL r.dR*y^r.shiftHalf)*A
  have Q:signedWeight p r (r.dL-1) (r.dR-1)*(-y)^(r.shiftHalf+2)=
      unsignedWeight p r (r.dL-1) (r.dR-1)*y^(r.shiftHalf+2):=by
    rw [weight_sign,nPow]
    linear_combination (unsignedWeight p r (r.dL-1) (r.dR-1)*y^(r.shiftHalf+2))*B
  unfold primaryRow unsignedRow
  rw [P,Q]
theorem actual_positive_row {p:ℕ}(y:ℝ){r:Row}(hr:r∈rowsAt p):
    primaryRow p y r=bosonRow p y r-fermionRow p y r:=by
  have E:=admissible hr
  unfold primaryRow bosonRow fermionRow unsignedRow
  simp_rw [weight_sign]
  have H:r.dL-1+(r.dR-1)+2=r.dL+r.dR:=by omega
  have Q:(-1:ℝ)^(r.dL-1+(r.dR-1))=(-1)^(r.dL+r.dR):=by
    calc
      _=(-1:ℝ)^(r.dL-1+(r.dR-1))*(-1)^2:=by norm_num
      _=(-1:ℝ)^(r.dL-1+(r.dR-1)+2):=by rw [pow_add (-1:ℝ) (r.dL-1+(r.dR-1)) 2]
      _=_:=by rw [H]
  rw [Q]
  by_cases h:(r.dL+r.dR)%2=0
  · rw [parity_power h]
    simp [h]
  · have Z:r.dL+r.dR=2*((r.dL+r.dR)/2)+1:=by omega
    have A:(-1:ℝ)^(r.dL+r.dR)= -1:=by conv_lhs=>rw [Z,pow_add,pow_mul];norm_num
    rw [A]
    simp only [h,if_false,neg_one_mul,zero_sub]
    split_ifs <;>ring
theorem sum_diff (l:List Row)(f g:Row→ℝ):
    (l.map f).sum-(l.map g).sum=(l.map (fun r=>f r-g r)).sum:=by
  induction l with
  | nil=>simp
  | cons r l IH=>simp only [List.map_cons,List.sum_cons,←IH];ring
theorem actual_split_chars(p:ℕ)(y:ℝ):
    bosonChar p y+fermionChar p y=primaryChar p (-y) ∧
      bosonChar p y-fermionChar p y=primaryChar p y:=by
  unfold bosonChar fermionChar primaryChar
  rw [←List.sum_map_add,sum_diff]
  constructor
  · apply congrArg List.sum;apply List.map_congr_left
    intro r hr
    rw [actual_negative_row y hr]
    unfold bosonRow fermionRow
    split_ifs <;>ring
  · apply congrArg List.sum;apply List.map_congr_left
    intro r hr
    rw [actual_positive_row y hr]
#print axioms actual_negative_row
#print axioms actual_positive_row
#print axioms actual_split_chars
end AdS5CFT4.Gauge.KKThermal
