import AdS5CFT4.Localization.KKSpectralCharacters
/-! Sum the independent nine-row KK short multiplet table for
levels n≥2, with the n=2 missing n−3 rows set to zero.
The spin fugacities are p,q for the two holomorphic descendants;
Y₁Y₂Y₃=pq. The SU(3) Cartan characters carry their actual scalar
grading in Y. The table's physical KK content is external input;
the signed character sum and convergence below are independent. -/
noncomputable section
open Complex Finset
namespace AdS5CFT4.Localization.KKIndex
def delay(f:ℕ→ℂ):ℕ→ℂ
  | 0 => 0
  | n+1 => f n
theorem delay_summable {f:ℕ→ℂ}(H:Summable f):Summable (delay f):=by
  apply (summable_nat_add_iff 1).mp
  simpa only [delay] using H
theorem delay_sum {f:ℕ→ℂ}(H:Summable f):(∑'n:ℕ,delay f n)=∑'n:ℕ,f n:=by
  rw [(delay_summable H).tsum_eq_zero_add]
  simp [delay]
theorem shift_summable {f:ℕ→ℂ}(H:Summable f)(k:ℕ):Summable (fun n:ℕ↦f (n+k)):=
  (summable_nat_add_iff k).mpr H
theorem shift_one {f:ℕ→ℂ}(H:Summable f):(∑'n:ℕ,f (n+1))=(∑'n:ℕ,f n)-f 0:=by
  have E:=H.tsum_eq_zero_add
  linear_combination -E
theorem shift_two {f:ℕ→ℂ}(H:Summable f):(∑'n:ℕ,f (n+2))=(∑'n:ℕ,f n)-f 0-f 1:=by
  have E:=H.sum_add_tsum_nat_add 2
  simp [sum_range_succ] at E
  linear_combination E
def rows(p q:ℂ)(Y:Fin 3→ℂ)(m:ℕ)(j:Fin 9):ℂ:=
 ![h Y (m+2),-(p+q)*h Y (m+1),p*q*h Y m,
   -mix Y (m+1),(p+q)*mix Y m,-(p*q)*delay (mix Y) m,
   p*q*h Y (m+1),-(p*q*(p+q))*h Y m,(p*q)^2*delay (h Y) m] j
def level (p q:ℂ)(Y:Fin 3→ℂ)(m:ℕ):ℂ:=
    h Y (m+2)-(p+q)*h Y (m+1)+p*q*h Y m-
    mix Y (m+1)+(p+q)*mix Y m-p*q*delay (mix Y) m+
    p*q*h Y (m+1)-p*q*(p+q)*h Y m+(p*q)^2*delay (h Y) m
theorem table_exact(p q:ℂ)(Y:Fin 3→ℂ)(m:ℕ):
    level p q Y m=∑j:Fin 9,rows p q Y m j:=by
  unfold level
  simp [rows,Fin.sum_univ_succ]
  ring
def graviton(p q:ℂ)(Y:Fin 3→ℂ):ℂ:=(∑'m:ℕ,level p q Y m)/((1-p)*(1-q))
theorem level_summable(p q:ℂ){Y:Fin 3→ℂ}(H:∀i,‖Y i‖<1):Summable (level p q Y):=by
  let A:=h_summable H
  let B:=mix_summable H
  unfold level
  exact (((((((shift_summable A 2).sub ((shift_summable A 1).mul_left (p+q))).add (A.mul_left (p*q))).sub
    (shift_summable B 1)).add (B.mul_left (p+q))).sub ((delay_summable B).mul_left (p*q))).add
    ((shift_summable A 1).mul_left (p*q))).sub (A.mul_left (p*q*(p+q))) |>.add ((delay_summable A).mul_left ((p*q)^2))
theorem raw_sum(p q:ℂ){Y:Fin 3→ℂ}(H:∀i,‖Y i‖<1)(R:denom Y≠0):
    (∑'m:ℕ,level p q Y m)=
      (1/D Y-1-e1 Y)-(p+q)*(1/D Y-1)+p*q*(1/D Y)-
      ((e2 Y-e3 Y)/D Y-e2 Y)+(p+q)*((e2 Y-e3 Y)/D Y)-
      (p*q)*((e2 Y-e3 Y)/D Y)+p*q*(1/D Y-1)-(p*q*(p+q))*(1/D Y)+(p*q)^2*(1/D Y):=by
  let A:=h_summable H
  let B:=mix_summable H
  have R1:Summable (fun m↦(p+q)*h Y (m+1)):=(shift_summable A 1).mul_left _
  have R2:Summable (fun m↦p*q*h Y m):=A.mul_left _
  have R3:Summable (fun m↦mix Y (m+1)):=shift_summable B 1
  have R4:Summable (fun m↦(p+q)*mix Y m):=B.mul_left _
  have R5:Summable (fun m↦p*q*delay (mix Y) m):=(delay_summable B).mul_left _
  have R6:Summable (fun m↦p*q*h Y (m+1)):=(shift_summable A 1).mul_left _
  have R7:Summable (fun m↦p*q*(p+q)*h Y m):=A.mul_left _
  have R8:Summable (fun m↦(p*q)^2*delay (h Y) m):=(delay_summable A).mul_left _
  have F1:=(shift_summable A 2).sub R1
  have F2:=F1.add R2
  have F3:=F2.sub R3
  have F4:=F3.add R4
  have F5:=F4.sub R5
  have F6:=F5.add R6
  have F7:=F6.sub R7
  unfold level
  rw [F7.tsum_add R8,F6.tsum_sub R7,F5.tsum_add R6,F4.tsum_sub R5,F3.tsum_add R4,F2.tsum_sub R3,F1.tsum_add R2,
    (shift_summable A 2).tsum_sub R1]
  simp only [tsum_mul_left,shift_one (h_summable H),shift_two (h_summable H),shift_one (mix_summable H),
    delay_sum (h_summable H),delay_sum (mix_summable H),sum_h H R,sum_mix H R,h_zero R,h_one R,mix_zero R]

/-- Gauge single-trace cycle formula in the convergent chamber.
Remove the decoupled U(1) singleton before comparing with IIB n≥2. -/
def singleTrace(p q:ℂ)(Y:Fin 3→ℂ):ℂ:=
  Y 0/(1-Y 0)+Y 1/(1-Y 1)+Y 2/(1-Y 2)-p/(1-p)-q/(1-q)
theorem graviton_matches {p q:ℂ}(P:‖p‖<1)(Q:‖q‖<1){Y:Fin 3→ℂ}
    (H:∀i,‖Y i‖<1)(R:denom Y≠0)(Bal:e3 Y=p*q):
    graviton p q Y=singleTrace p q Y-AdS5CFT4.SUSY.OneLetter.f p q Y:=by
  unfold graviton
  rw [raw_sum p q H R,Bal]
  unfold singleTrace AdS5CFT4.SUSY.OneLetter.f AdS5CFT4.SUSY.OneLetter.numer
  simp [AdS5CFT4.SUSY.OneLetter.pair,Fin.sum_univ_three,e1,e2,D]
  unfold e3 at Bal
  field_simp [one_ne (H 0),one_ne (H 1),one_ne (H 2),one_ne P,one_ne Q]
  linear_combination (-(2:ℂ)*(1-p)*(1-q))*Bal
#print axioms raw_sum
#print axioms graviton_matches
end AdS5CFT4.Localization.KKIndex
