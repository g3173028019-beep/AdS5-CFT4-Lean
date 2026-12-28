import Mathlib
/-! # Complex Wall Andréief identity
Reconstructed mathematical hook: ordinary product Lebesgue integration
of two alternants built from arbitrary orbitals. Every mixed one-variable
product is integrable. This is not restricted to Hermite eigenfunctions.
The determinant-expansion strategy is shared with WilsonMultiplicative. -/
open MeasureTheory Finset Matrix
noncomputable section
namespace AdS5CFT4.Localization.WallAndreief
abbrev Orbit (n:ℕ):=Fin n→ℝ→ℂ
def S {n:ℕ}(f:Orbit n)(x:Fin n→ℝ):ℂ:=(Matrix.of fun i j ↦f j (x i)).det
def G {n:ℕ}(f g:Orbit n):Matrix (Fin n) (Fin n) ℂ:=Matrix.of fun i j ↦∫t:ℝ,f i t*g j t
abbrev eps {n:ℕ}(p:Equiv.Perm (Fin n)):ℂ:=((p.sign:ℤ):ℂ)
theorem expansion {n:ℕ}(f:Orbit n)(x:Fin n→ℝ):
    S f x=∑p:Equiv.Perm (Fin n),eps p*∏i,f (p i) (x i):=by
  rw [S,←Matrix.det_transpose,Matrix.det_apply'];rfl
def sector {n:ℕ}(f g:Orbit n)(p q:Equiv.Perm (Fin n))(x:Fin n→ℝ):=
  eps p*eps q*∏i,f (q i) (x i)*g (p i) (x i)
theorem expand {n:ℕ}(f g:Orbit n)(x:Fin n→ℝ):
    S f x*S g x=∑p:Equiv.Perm (Fin n),∑q:Equiv.Perm (Fin n),sector f g p q x:=by
  rw [mul_comm,expansion,expansion]
  simp_rw [sum_mul,mul_sum];apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _;simp [sector,prod_mul_distrib];ring
theorem sector_L1 {n:ℕ}{f g:Orbit n}(H:∀i j,Integrable (fun t ↦f i t*g j t))(p q:Equiv.Perm (Fin n)):
    Integrable (sector f g p q):=
  (Integrable.fintype_prod (f:=fun i:Fin n ↦fun t:ℝ ↦f (q i) t*g (p i) t)
   (μ:=fun _:Fin n ↦volume) (fun i ↦H (q i) (p i))).const_mul _
theorem sector_I {n:ℕ}(f g:Orbit n)(p q:Equiv.Perm (Fin n)):
    (∫x:Fin n→ℝ,sector f g p q x)=eps p*eps q*∏i,G f g (q i) (p i):=by
  unfold sector G;rw [integral_const_mul];congr 1
  exact integral_fintype_prod_volume_eq_prod (fun i:Fin n ↦fun t:ℝ ↦f (q i) t*g (p i) t)
theorem row {n:ℕ}(A:Matrix (Fin n) (Fin n) ℂ)(p:Equiv.Perm (Fin n)):
    (∑q:Equiv.Perm (Fin n),eps p*eps q*∏i,A (q i) (p i))=A.det:=by
  calc _=eps p*(A.submatrix id p).det:=by
         rw [Matrix.det_apply',mul_sum];apply sum_congr rfl;intro q _
         simp only [Matrix.submatrix_apply,id_eq,mul_assoc]
       _=_:=by
         rw [Matrix.det_permute'];change eps p*(eps p*A.det)=A.det
         rw [←mul_assoc,show eps p*eps p=1 by exact_mod_cast Int.isUnit_mul_self p.sign.isUnit,one_mul]
theorem L1 {n:ℕ}{f g:Orbit n}(H:∀i j,Integrable (fun t ↦f i t*g j t)):
    Integrable (fun x ↦S f x*S g x):=by
  simp_rw [expand];exact integrable_finsetSum _ (fun p _ ↦integrable_finsetSum _ (fun q _ ↦sector_L1 H p q))
theorem integral {n:ℕ}{f g:Orbit n}(H:∀i j,Integrable (fun t ↦f i t*g j t)):
    (∫x:Fin n→ℝ,S f x*S g x)=(n.factorial:ℂ)*(G f g).det:=by
  simp_rw [expand]
  rw [integral_finsetSum _ (fun p _ ↦integrable_finsetSum _ (fun q _ ↦sector_L1 H p q))]
  simp_rw [integral_finsetSum _ (fun q _ ↦sector_L1 H _ q),sector_I,row]
  simp [Fintype.card_perm]
#print axioms integral
end AdS5CFT4.Localization.WallAndreief
