import AdS5CFT4.Localization.ProjectiveCrosscapPhase
/-! The actual flat involutive Cartan holonomy is characterized by
its two multiplicities. The eta phase in Eq.(3.33) equals
(-1)^{r(N-r)}, not a universal normalization. In SU(N) the
determinant-one restriction makes this phase trivial; in U(N) even
rank it distinguishes the odd-cardinality sectors. -/
open Matrix Finset Real
noncomputable section
namespace AdS5CFT4.Localization.ProjectiveCrosscap
open WallRootLimit (rootProd)
def ones {n:ℕ}(m:Fin n→Bool):ℕ:=∑i,if m i then 1 else 0
def zeros {n:ℕ}(m:Fin n→Bool):ℕ:=∑i,if m i then 0 else 1
theorem counts {n:ℕ}(m:Fin n→Bool):ones m+zeros m=n:=by
  unfold ones zeros;rw [←sum_add_distrib]
  have E(i:Fin n):(if m i then 1 else 0)+(if m i then 0 else 1)=1:=by cases m i <;> rfl
  simp_rw [E]
  simp
def crossCount {n:ℕ}(m:Fin n→Bool):ℕ:=
  ∑i,∑j∈univ.filter (i<·),if m j=m i then 0 else 1
theorem cross_split {n:ℕ}(m:Fin (n+1)→Bool):
    crossCount m=(if m 0 then zeros (fun i:Fin n↦m i.succ) else ones (fun i:Fin n↦m i.succ))+
        crossCount (fun i:Fin n↦m i.succ):=by
  unfold crossCount ones zeros
  rw [Fin.sum_univ_succ]
  simp only [sum_filter,Fin.sum_univ_succ,lt_irrefl,Fin.not_lt_zero,↓reduceIte,Fin.succ_pos,Fin.succ_lt_succ_iff,zero_add]
  cases H:m 0
  · simp only [H,Bool.false_eq_true,↓reduceIte]
    have E(i:Fin n):(if m i.succ = false then (0:ℕ) else 1)=(if m i.succ then 1 else 0):=by
      cases H2:m i.succ <;> simp [H2]
    simp_rw [E]
  · simp [H]
theorem cross_exact {n:ℕ}(m:Fin n→Bool):crossCount m=ones m*zeros m:=by
  induction n with
  |zero=>simp [crossCount,ones,zeros]
  |succ n IH=>
    rw [cross_split,IH]
    unfold ones zeros
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    cases H:m 0 <;> simp [H,Nat.mul_add,Nat.add_mul,Nat.add_comm]
theorem phase_count {n:ℕ}(m:Fin n→Bool):phase m=(-1:ℝ)^(crossCount m):=by
  unfold phase rootProd crossCount
  have H(i j:Fin n):rootSign (m j) (m i)=(-1:ℝ)^(if m j=m i then 0 else 1):=by
    unfold rootSign;split <;> simp
  simp_rw [H,Finset.prod_pow_eq_pow_sum]
theorem phase_mult {n:ℕ}(m:Fin n→Bool):phase m=(-1:ℝ)^(ones m*zeros m):=by rw [phase_count,cross_exact]
def bitSign(e:Bool):ℝ:=(-1)^ (if e then 1 else 0:ℕ)
def holonomy {n:ℕ}(m:Fin n→Bool):Matrix (Fin n) (Fin n) ℝ:=diagonal (fun i↦bitSign (m i))
theorem involution {n:ℕ}(m:Fin n→Bool):holonomy m*holonomy m=1:=by
  unfold holonomy;rw [diagonal_mul_diagonal];ext i j
  by_cases E:i=j
  · subst j;cases H:m i <;> simp [bitSign,H]
  · simp [Matrix.diagonal_apply_ne _ E,Matrix.one_apply_ne E]
theorem hol_det {n:ℕ}(m:Fin n→Bool):(holonomy m).det=(-1:ℝ)^(ones m):=by
  unfold holonomy bitSign ones
  rw [det_diagonal,Finset.prod_pow_eq_pow_sum]
theorem SU_phase {n:ℕ}(m:Fin n→Bool)(D:(holonomy m).det=1):phase m=1:=by
  rw [hol_det] at D
  rw [phase_mult,pow_mul,D,one_pow]
theorem bit_sum {n:ℕ}(m:Fin n→Bool):∑i,bit (m i)=(ones m:ℝ):=by
  unfold ones;push_cast
  apply sum_congr rfl;intro i _;cases m i <;> simp [bit]
theorem ordered_quad {n:ℕ}(m:Fin n→Bool):
    ∑i:Fin n,∑j:Fin n,(bit (m i)-bit (m j))^2=2*(ones m:ℝ)*(zeros m:ℝ):=by
  have E(i j:Fin n):(bit (m i)-bit (m j))^2=bit (m i)+bit (m j)-2*bit (m i)*bit (m j):=by
    cases m i <;> cases m j <;> norm_num [bit]
  simp_rw [E,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum,bit_sum]
  have C: (ones m:ℝ)+(zeros m:ℝ)=n:=by exact_mod_cast counts m
  have F:(∑i:Fin n,2*bit (m i)*(ones m:ℝ))=(ones m:ℝ)^2*2:=by
    rw [←sum_mul,←mul_sum,bit_sum];ring
  rw [F,←C];ring
theorem eta_phase {n:ℕ}(m:Fin n→Bool):
    Complex.exp (((π:ℝ):ℂ)*Complex.I/2*((∑i:Fin n,∑j:Fin n,(bit (m i)-bit (m j))^2:ℝ):ℂ))=(phase m:ℂ):=by
  rw [ordered_quad,phase_mult]
  push_cast
  rw [show (π:ℂ)*Complex.I/2*(2*(ones m:ℂ)*(zeros m:ℂ))=
    ((ones m*zeros m:ℕ):ℂ)*((π:ℂ)*Complex.I) by push_cast;ring,
    Complex.exp_natCast_mul,Complex.exp_pi_mul_I]
#print axioms involution
#print axioms phase_mult
#print axioms SU_phase
#print axioms eta_phase
end AdS5CFT4.Localization.ProjectiveCrosscap
