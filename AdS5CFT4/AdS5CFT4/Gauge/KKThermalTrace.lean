import AdS5CFT4.Gauge.KKThermalParity
import AdS5CFT4.Gauge.S5KKCommonPrimary
/-! Genuine ordinary thermal trace (not an index or signed
Casimir) of the full linearized IIB KK spectrum on global
AdS5×S5, or its freely acting RP5 even-level projection.
Two fugacity arguments keep actual positive energy suppression
y^{2p+2k} while allowing ±y on the primary statistics. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKThermal
open Real AdS5CFT4.Moduli.KKWeyl
open AdS5CFT4.Gauge.RP5KK (mom mom_hasSum desc desc_hasSum real_pair_hasSum)
def step(even:Bool):ℕ:=if even then 2 else 1
def level(even:Bool)(n:ℕ):ℕ:=step even*n+2
def tPow(even:Bool)(y:ℝ):ℝ:=y^(2*step even)
def weighted(even:Bool)(y z:ℝ)(n:ℕ):ℝ:=y^(2*level even n)*primaryChar (level even n) z
def first(even:Bool)(y z:ℝ):ℝ:=y^4*primaryChar 2 z+if even then 0 else y^6*primaryChar 3 z
def Acoef(even:Bool)(z:ℝ)(j:Fin 5):ℝ:=
    (step even:ℝ)^j.val*(if j=0 then A0 z else if j=1 then A1 z else if j=2 then A2 z else if j=3 then A3 z else A4 z)
def tailMoment(even:Bool)(y z:ℝ):ℝ:=∑j:Fin 5,Acoef even z j*mom j.val (tPow even y)
def primarySum(even:Bool)(y z:ℝ):ℝ:= first even y z+y^8*tailMoment even y z
theorem poly_hasSum {t:ℝ}(ht:‖t‖<1)(c:Fin 5→ℝ):
    HasSum (fun n:ℕ=> ∑j:Fin 5,c j*((n:ℝ)^j.val*t^n))
      (∑j:Fin 5,c j*mom j.val t):=by
  exact hasSum_sum fun j _=>(mom_hasSum ht j.val).mul_left (c j)
theorem tPow_norm (even:Bool){y:ℝ}(hy:0<y)(hy1:y<1):‖tPow even y‖<1:=by
  unfold tPow
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hy.le _)]
  exact pow_lt_one₀ hy.le hy1 (by cases even <;>norm_num [step])
theorem actual_primary_hasSum (even:Bool){y:ℝ}(hy:0<y)(hy1:y<1)(z:ℝ):
    HasSum (weighted even y z) (primarySum even y z):=by
  have H:=(poly_hasSum (tPow_norm even hy hy1) (Acoef even z)).mul_left (y^8)
  cases even
  · rw [←hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,primarySum]
    convert H using 1
    · funext n
      unfold weighted level step
      change y^(2*(1*(n+2)+2))*primaryChar (1*(n+2)+2) z=_
      rw [show 1*(n+2)+2=n+4 by omega,primary_massive n]
      rw [show 2*(n+4)=8+2*n by omega,pow_add,pow_mul]
      norm_num [Acoef,tPow,step,Fin.sum_univ_succ]
      ring
    · unfold first weighted level step tailMoment
      norm_num
  · rw [←hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one,primarySum]
    convert H using 1
    · funext n
      unfold weighted level step
      change y^(2*(2*(n+1)+2))*primaryChar (2*(n+1)+2) z=_
      rw [show 2*(n+1)+2=2*n+4 by omega,primary_massive (2*n)]
      rw [show 2*(2*n+4)=8+4*n by omega,pow_add,pow_mul]
      norm_num [Acoef,tPow,step,Fin.sum_univ_succ]
      push_cast
      ring
    · unfold first weighted level step tailMoment
      norm_num
def paired(even:Bool)(y z:ℝ)(q:ℕ×ℕ):ℝ:=weighted even y z q.1*desc q.2*(y^2)^q.2
def trace(even:Bool)(y z:ℝ):ℝ:=∑'q:ℕ×ℕ,paired even y z q
theorem actual_trace_hasSum(even:Bool){y:ℝ}(hy:0<y)(hy1:y<1)(z:ℝ):
    HasSum (paired even y z) (primarySum even y z/(1-y^2)^4):=by
  have T:‖y^2‖<1:=by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact pow_lt_one₀ hy.le hy1 (by norm_num)
  convert real_pair_hasSum (actual_primary_hasSum even hy hy1 z) (desc_hasSum T) using 1
  · funext q;unfold paired;ring
  · ring
theorem actual_trace(even:Bool){y:ℝ}(hy:0<y)(hy1:y<1)(z:ℝ):
    trace even y z=primarySum even y z/(1-y^2)^4:=(actual_trace_hasSum even hy hy1 z).tsum_eq
def bosonPair(even:Bool)(y:ℝ)(q:ℕ×ℕ):ℝ:=
    y^(2*level even q.1)*bosonChar (level even q.1) y*desc q.2*(y^2)^q.2
def fermionPair(even:Bool)(y:ℝ)(q:ℕ×ℕ):ℝ:=
    y^(2*level even q.1)*fermionChar (level even q.1) y*desc q.2*(y^2)^q.2
def ZB(even:Bool)(y:ℝ):ℝ:=∑'q:ℕ×ℕ,bosonPair even y q
def ZF(even:Bool)(y:ℝ):ℝ:=∑'q:ℕ×ℕ,fermionPair even y q
theorem actual_B_hasSum(even:Bool){y:ℝ}(hy:0<y)(hy1:y<1):
    HasSum (bosonPair even y) ((trace even y (-y)+trace even y y)/2):=by
  have A:HasSum (paired even y (-y)) (trace even y (-y)):=(actual_trace_hasSum even hy hy1 (-y)).summable.hasSum
  have B:HasSum (paired even y y) (trace even y y):=(actual_trace_hasSum even hy hy1 y).summable.hasSum
  convert (A.add B).mul_left (1/2:ℝ) using 1
  · funext q
    have E:=actual_split_chars (level even q.1) y
    unfold bosonPair paired weighted
    linear_combination y^(2*level even q.1)*desc q.2*(y^2)^q.2/2*(E.1+E.2)
  · ring
theorem actual_F_hasSum(even:Bool){y:ℝ}(hy:0<y)(hy1:y<1):
    HasSum (fermionPair even y) ((trace even y (-y)-trace even y y)/2):=by
  have A:HasSum (paired even y (-y)) (trace even y (-y)):=(actual_trace_hasSum even hy hy1 (-y)).summable.hasSum
  have B:HasSum (paired even y y) (trace even y y):=(actual_trace_hasSum even hy hy1 y).summable.hasSum
  convert (A.sub B).mul_left (1/2:ℝ) using 1
  · funext q
    have E:=actual_split_chars (level even q.1) y
    unfold fermionPair paired weighted
    linear_combination y^(2*level even q.1)*desc q.2*(y^2)^q.2/2*(E.1-E.2)
  · ring
theorem actual_BF(even:Bool){y:ℝ}(hy:0<y)(hy1:y<1):
    ZB even y=(trace even y (-y)+trace even y y)/2 ∧
    ZF even y=(trace even y (-y)-trace even y y)/2:=
  ⟨(actual_B_hasSum even hy hy1).tsum_eq,(actual_F_hasSum even hy hy1).tsum_eq⟩
#print axioms actual_primary_hasSum
#print axioms actual_trace_hasSum
#print axioms actual_B_hasSum
#print axioms actual_F_hasSum
end AdS5CFT4.Gauge.KKThermal
