import AdS5CFT4.Localization.SchurGasSpectrum
/-! # Genuine finite-mode canonical Schur gas on the circle
Finite Fourier cutoff with arbitrary distinct odd frequencies.
Expand the literal determinant, not a presumed occupation measure.
Fubini + true circle orthogonality reduce each assignment to the
determinant of its equality matrix: repeated occupations vanish,
injective assignments have unit determinant. This is a finite
canonical fermionic integral before any infinite-mode limit.
-/
noncomputable section
open Complex Matrix Finset MeasureTheory
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.SchurGas
variable {m:Type*} [Fintype m] [DecidableEq m] {n:ℕ}
def cutKernel (p:m→ℤ)(w:m→ℂ)(x y:ℝ):ℂ:=
  ∑j:m,w j*orbit (p j) x*conj (orbit (p j) y)
def cutDensity(p:m→ℤ)(w:m→ℂ)(x:Fin n→ℝ):ℂ:=
  (Matrix.of (fun i j↦cutKernel p w (x i) (x j))).det
def eps(s:Equiv.Perm (Fin n)):ℂ:=((s.sign:ℤ):ℂ)
def occWeight(w:m→ℂ)(a:Fin n→m):ℂ:=∏i,w (a i)
def term(p:m→ℤ)(w:m→ℂ)(a:Fin n→m)(s:Equiv.Perm (Fin n))(x:Fin n→ℝ):ℂ:=
  eps s*∏i,w (a i)*orbit (p (a i)) (x (s i))*conj (orbit (p (a i)) (x i))

theorem expand_cut(p:m→ℤ)(w:m→ℂ)(x:Fin n→ℝ):
    cutDensity p w x=∑s:Equiv.Perm (Fin n),∑a:Fin n→m,term p w a s x:=by
  unfold cutDensity
  rw [Matrix.det_apply']
  apply sum_congr rfl;intro s _
  simp only [Matrix.of_apply,cutKernel]
  rw [Fintype.prod_sum,mul_sum]
  rfl
theorem term_rearranged(p:m→ℤ)(w:m→ℂ)(a:Fin n→m)(s:Equiv.Perm (Fin n))(x:Fin n→ℝ):
    term p w a s x=eps s*occWeight w a*
      ∏i,orbit (p (a (s.symm i))) (x i)*conj (orbit (p (a i)) (x i)):=by
  have E:(∏i:Fin n,orbit (p (a i)) (x (s i)))=
      ∏i:Fin n,orbit (p (a (s.symm i))) (x i):=by
    simpa only [Equiv.symm_apply_apply] using
      Equiv.prod_comp s (fun i↦orbit (p (a (s.symm i))) (x i))
  unfold term occWeight
  simp only [prod_mul_distrib,E]
  ring
theorem term_i(p:m→ℤ)(w:m→ℂ)(a:Fin n→m)(s:Equiv.Perm (Fin n)):
    Integrable (term p w a s) (angles n):=by
  rw [show term p w a s=(fun x↦eps s*occWeight w a*
      ∏i,orbit (p (a (s.symm i))) (x i)*conj (orbit (p (a i)) (x i))) from funext (term_rearranged p w a s)]
  exact (Integrable.fintype_prod (μ:=fun _:Fin n↦circle)
    (f:=fun i:Fin n↦fun x:ℝ↦orbit (p (a (s.symm i))) x*conj (orbit (p (a i)) x))
    (fun i↦orbit_mix_i _ _)).const_mul _
def eqMat(a:Fin n→m):Matrix (Fin n) (Fin n) ℂ:=
  Matrix.of (fun i j↦if a i=a j then 1 else 0)
theorem term_integral(p:m→ℤ)(P:Function.Injective p)(w:m→ℂ)(a:Fin n→m)(s:Equiv.Perm (Fin n)):
    (∫x,term p w a s x ∂angles n)=eps s*occWeight w a*∏i,eqMat a (s i) i:=by
  simp_rw [term_rearranged,integral_const_mul]
  congr 1
  have I:=integral_fin_nat_prod_eq_prod (μ:=fun _:Fin n↦circle)
    (fun i:Fin n↦fun x:ℝ↦orbit (p (a (s.symm i))) x*conj (orbit (p (a i)) x))
  erw [I]
  simp_rw [orthogonality,P.eq_iff]
  have E:(∏i:Fin n,if a (s.symm i)=a i then (1:ℂ) else 0)=
      ∏i:Fin n,if a i=a (s i) then (1:ℂ) else 0:=by
    symm
    simpa only [Equiv.symm_apply_apply] using
      Equiv.prod_comp s (fun i↦if a (s.symm i)=a i then (1:ℂ) else 0)
  rw [E]
  apply prod_congr rfl;intro i _
  simp [eqMat,eq_comm]
theorem cut_i(p:m→ℤ)(w:m→ℂ)(n:ℕ):
    Integrable (cutDensity p w : (Fin n→ℝ)→ℂ) (angles n):=by
  rw [show (cutDensity p w : (Fin n→ℝ)→ℂ)=(fun x↦∑s:Equiv.Perm (Fin n),∑a:Fin n→m,term p w a s x) from funext (expand_cut p w)]
  exact integrable_finsetSum _ (fun s _↦integrable_finsetSum _ (fun a _↦term_i p w a s))
theorem eqMat_det(a:Fin n→m):
    (eqMat a).det=if Function.Injective a then (1:ℂ) else 0:=by
  classical
  by_cases A:Function.Injective a
  · rw [if_pos A]
    have E:eqMat a=1:=by
      ext i j;simp [eqMat,A.eq_iff,Matrix.one_apply]
    rw [E,Matrix.det_one]
  · rw [if_neg A]
    obtain ⟨i,j,E,N⟩:=Function.not_injective_iff.mp A
    apply Matrix.det_zero_of_row_eq N
    funext k;simp [eqMat,E]

theorem cut_integral(p:m→ℤ)(P:Function.Injective p)(w:m→ℂ)(n:ℕ):
    (∫x,cutDensity p w x ∂angles n)=∑a:Fin n→m,
        if Function.Injective a then occWeight w a else 0:=by
  classical
  simp_rw [expand_cut]
  rw [integral_finsetSum _ (fun s _↦integrable_finsetSum _ (fun a _↦term_i p w a s))]
  simp_rw [integral_finsetSum _ (fun a _↦term_i p w a _),term_integral p P]
  rw [sum_comm]
  apply sum_congr rfl;intro a _
  calc _=occWeight w a*(eqMat a).det:=by
         rw [Matrix.det_apply',mul_sum]
         apply sum_congr rfl;intro s _
         unfold eps;ring
       _=_:=by rw [eqMat_det];split_ifs <;>simp_all
def canonicalCut(p:m→ℤ)(w:m→ℂ)(n:ℕ):ℂ:=
  (∫x,cutDensity p w x ∂angles n)/(n.factorial:ℂ)
theorem cut_partition(p:m→ℤ)(P:Function.Injective p)(w:m→ℂ)(n:ℕ):
    canonicalCut p w n=(∑a:Fin n→m,
        if Function.Injective a then occWeight w a else 0)/(n.factorial:ℂ):=by
  unfold canonicalCut;rw [cut_integral p P]
#print axioms term_integral
#print axioms cut_integral
#print axioms cut_partition
end AdS5CFT4.Localization.SchurGas
