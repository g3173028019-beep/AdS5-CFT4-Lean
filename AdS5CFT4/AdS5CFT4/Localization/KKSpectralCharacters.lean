import AdS5CFT4.SUSY.IndexLetterTrace
/-! Actual generic SU(3) Weyl characters of the (a,0) and
(a,1) representations in the protected KK multiplets of
Kinney–Maldacena–Minwalla–Raju hep-th/0510251 Table 3 and
App.C.4. Variables Y_i include the scalar's common grading.
Use literal three-dimensional alternants and true geometric
series; do not define the result by the target single-trace index.
The Weyl character theorem, and KK multiplet table, are physical/
representation-theoretic inputs. -/
noncomputable section
open Complex Matrix Finset
namespace AdS5CFT4.Localization.KKIndex
def determinant (a b c:ℕ)(Y:Fin 3→ℂ):ℂ:=(Matrix.of (fun i j:Fin 3↦Y i^(![a,b,c] j))).det
def denom(Y:Fin 3→ℂ):ℂ:=determinant 2 1 0 Y
def h(Y:Fin 3→ℂ)(a:ℕ):ℂ:=determinant (a+2) 1 0 Y/denom Y
def mix(Y:Fin 3→ℂ)(a:ℕ):ℂ:=determinant (a+3) 2 0 Y/denom Y
def e1(Y:Fin 3→ℂ):ℂ:=Y 0+Y 1+Y 2
def e2(Y:Fin 3→ℂ):ℂ:=Y 0*Y 1+Y 0*Y 2+Y 1*Y 2
def e3(Y:Fin 3→ℂ):ℂ:=Y 0*Y 1*Y 2
def D(Y:Fin 3→ℂ):ℂ:=(1-Y 0)*(1-Y 1)*(1-Y 2)
def A(Y:Fin 3→ℂ)(i:Fin 3):ℂ:=![Y 0^2*(Y 1-Y 2),Y 1^2*(Y 2-Y 0),Y 2^2*(Y 0-Y 1)] i
def B(Y:Fin 3→ℂ)(i:Fin 3):ℂ:=![Y 0^3*(Y 1^2-Y 2^2),Y 1^3*(Y 2^2-Y 0^2),Y 2^3*(Y 0^2-Y 1^2)] i
theorem determinant_h (Y:Fin 3→ℂ)(n:ℕ):
    determinant (n+2) 1 0 Y=∑i,A Y i*Y i^n:=by
  unfold determinant A
  simp [Matrix.det_fin_three,Fin.sum_univ_three,pow_add]
  ring
theorem determinant_mix (Y:Fin 3→ℂ)(n:ℕ):
    determinant (n+3) 2 0 Y=∑i,B Y i*Y i^n:=by
  unfold determinant B
  simp [Matrix.det_fin_three,Fin.sum_univ_three,pow_add]
  ring
theorem h_zero {Y:Fin 3→ℂ}(R:denom Y≠0):h Y 0=1:=by unfold h denom at *;simpa using div_self R
theorem h_one {Y:Fin 3→ℂ}(R:denom Y≠0):h Y 1=e1 Y:=by
  unfold h
  rw [div_eq_iff R]
  simp [determinant_h,denom,A,e1,Fin.sum_univ_three]
  ring
theorem mix_zero {Y:Fin 3→ℂ}(R:denom Y≠0):mix Y 0=e2 Y:=by
  unfold mix
  rw [div_eq_iff R]
  simp [determinant_mix,determinant_h,denom,A,B,e2,Fin.sum_univ_three]
  ring
theorem det_ne {Y:Fin 3→ℂ}(R:Function.Injective Y):denom Y≠0:=by
  unfold denom determinant
  simp [Matrix.det_fin_three]
  have F:(Y 0-Y 1)*(Y 0-Y 2)*(Y 1-Y 2)≠0:=by
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (R.ne (by decide:(0:Fin 3)≠1)))
      (sub_ne_zero.mpr (R.ne (by decide:(0:Fin 3)≠2)))) (sub_ne_zero.mpr (R.ne (by decide:(1:Fin 3)≠2)))
  convert F using 1 <;>ring
theorem h_decomp(Y:Fin 3→ℂ)(n:ℕ):h Y n=∑i,(A Y i/denom Y)*Y i^n:=by
  unfold h
  rw [determinant_h,Finset.sum_div]
  apply sum_congr rfl;intro i _;ring
theorem mix_decomp(Y:Fin 3→ℂ)(n:ℕ):mix Y n=∑i,(B Y i/denom Y)*Y i^n:=by
  unfold mix
  rw [determinant_mix,Finset.sum_div]
  apply sum_congr rfl;intro i _;ring
theorem h_summable{Y:Fin 3→ℂ}(H:∀i,‖Y i‖<1):Summable (h Y):=by
  have G(i:Fin 3):Summable (fun n:ℕ↦(A Y i/denom Y)*Y i^n):=
    (summable_geometric_of_norm_lt_one (H i)).mul_left _
  have S:=summable_sum (s:=univ) (fun i _↦G i)
  exact S.congr (fun n↦(h_decomp Y n).symm)
theorem mix_summable{Y:Fin 3→ℂ}(H:∀i,‖Y i‖<1):Summable (mix Y):=by
  have G(i:Fin 3):Summable (fun n:ℕ↦(B Y i/denom Y)*Y i^n):=
    (summable_geometric_of_norm_lt_one (H i)).mul_left _
  have S:=summable_sum (s:=univ) (fun i _↦G i)
  exact S.congr (fun n↦(mix_decomp Y n).symm)
theorem one_ne {y:ℂ}(H:‖y‖<1):1-y≠0:=by
  intro E;have F:=sub_eq_zero.mp E;rw [←F,norm_one] at H;exact (lt_irrefl _ H)
theorem sum_h {Y:Fin 3→ℂ}(H:∀i,‖Y i‖<1)(R:denom Y≠0):
    (∑'n:ℕ,h Y n)=1/D Y:=by
  simp_rw [h_decomp,Summable.tsum_finsetSum (fun i _↦(summable_geometric_of_norm_lt_one (H i)).mul_left _),
    tsum_mul_left,tsum_geometric_of_norm_lt_one (H _)]
  unfold D
  simp [A,Fin.sum_univ_three]
  field_simp [R,one_ne (H 0),one_ne (H 1),one_ne (H 2)]
  unfold denom determinant
  simp [Matrix.det_fin_three]
  ring
theorem sum_mix {Y:Fin 3→ℂ}(H:∀i,‖Y i‖<1)(R:denom Y≠0):
    (∑'n:ℕ,mix Y n)=(e2 Y-e3 Y)/D Y:=by
  simp_rw [mix_decomp,Summable.tsum_finsetSum (fun i _↦(summable_geometric_of_norm_lt_one (H i)).mul_left _),
    tsum_mul_left,tsum_geometric_of_norm_lt_one (H _)]
  unfold D e2 e3
  simp [B,Fin.sum_univ_three]
  field_simp [R,one_ne (H 0),one_ne (H 1),one_ne (H 2)]
  unfold denom determinant
  simp [Matrix.det_fin_three]
  ring
#print axioms sum_h
#print axioms sum_mix
end AdS5CFT4.Localization.KKIndex
