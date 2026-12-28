import AdS5CFT4.Protected.GiantWorldvolumeRealJets

/-! Exact actual 4x4 determinant second jet from the usual real
Laplace expansion, expressed in the verified scalar jet operations.
No expansion in guessed metric invariants or dropped off-diagonal
entries. The 3x3 minors use true ordered submatrix columns. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open Matrix Finset

def jthree(u v w:Data):Data:=jmul (jmul u v) w

def det3Data(A:Fin 3→Fin 3→Data):Data:=
 jsub (jadd (jadd (jsub (jsub (jthree (A 0 0) (A 1 1) (A 2 2)) (jthree (A 0 0) (A 1 2) (A 2 1)))
  (jthree (A 0 1) (A 1 0) (A 2 2))) (jthree (A 0 1) (A 1 2) (A 2 0)))
  (jthree (A 0 2) (A 1 0) (A 2 1))) (jthree (A 0 2) (A 1 1) (A 2 0))

theorem jet_det3(f:Fin 3→Fin 3→ℝ→ℝ)(A:Fin 3→Fin 3→Data)(H:∀i j,Jet (f i j) (A i j)):
 Jet (fun t=>Matrix.det (fun i j=>f i j t:Matrix (Fin 3) (Fin 3) ℝ)) (det3Data A):=by
 have E:(fun t=>Matrix.det (fun i j=>f i j t:Matrix (Fin 3) (Fin 3) ℝ))=
  fun t=>f 0 0 t*f 1 1 t*f 2 2 t-f 0 0 t*f 1 2 t*f 2 1 t-f 0 1 t*f 1 0 t*f 2 2 t+
   f 0 1 t*f 1 2 t*f 2 0 t+f 0 2 t*f 1 0 t*f 2 1 t-f 0 2 t*f 1 1 t*f 2 0 t:=by
  funext t;exact Matrix.det_fin_three _
 rw [E]
 unfold det3Data jthree
 exact jet_sub (jet_add (jet_add (jet_sub (jet_sub (jet_mul (jet_mul (H 0 0) (H 1 1)) (H 2 2))
  (jet_mul (jet_mul (H 0 0) (H 1 2)) (H 2 1))) (jet_mul (jet_mul (H 0 1) (H 1 0)) (H 2 2)))
  (jet_mul (jet_mul (H 0 1) (H 1 2)) (H 2 0))) (jet_mul (jet_mul (H 0 2) (H 1 0)) (H 2 1)))
  (jet_mul (jet_mul (H 0 2) (H 1 1)) (H 2 0))

def minorData(A:Fin 4→Fin 4→Data)(j:Fin 4):Fin 3→Fin 3→Data:=fun i k=>A i.succ (j.succAbove k)
def det4Data(A:Fin 4→Fin 4→Data):Data:=
 jsub (jadd (jsub (jmul (A 0 0) (det3Data (minorData A 0))) (jmul (A 0 1) (det3Data (minorData A 1))))
  (jmul (A 0 2) (det3Data (minorData A 2)))) (jmul (A 0 3) (det3Data (minorData A 3)))

theorem jet_det4(f:Fin 4→Fin 4→ℝ→ℝ)(A:Fin 4→Fin 4→Data)(H:∀i j,Jet (f i j) (A i j)):
 Jet (fun t=>Matrix.det (fun i j=>f i j t:Matrix (Fin 4) (Fin 4) ℝ)) (det4Data A):=by
 let M(j:Fin 4)(t:ℝ):=Matrix.det (fun i k=>f i.succ (j.succAbove k) t:Matrix (Fin 3) (Fin 3) ℝ)
 have E:(fun t=>Matrix.det (fun i j=>f i j t:Matrix (Fin 4) (Fin 4) ℝ))=
  fun t=>f 0 0 t*M 0 t-f 0 1 t*M 1 t+f 0 2 t*M 2 t-f 0 3 t*M 3 t:=by
  funext t
  let B:Matrix (Fin 4) (Fin 4) ℝ:=fun i j=>f i j t
  change Matrix.det B=_
  rw [Matrix.det_succ_row_zero B]
  have Q(j:Fin 4):Matrix.det (B.submatrix Fin.succ j.succAbove)=M j t:=rfl
  simp_rw [Q]
  norm_num [Fin.sum_univ_succ,B] <;>ring
 rw [E]
 have Q(j:Fin 4):Jet (M j) (det3Data (minorData A j)):=jet_det3 _ _ (fun i k=>H i.succ (j.succAbove k))
 unfold det4Data
 exact jet_sub (jet_add (jet_sub (jet_mul (H 0 0) (Q 0)) (jet_mul (H 0 1) (Q 1))) (jet_mul (H 0 2) (Q 2))) (jet_mul (H 0 3) (Q 3))

#print axioms jet_det3
#print axioms jet_det4
end AdS5CFT4.Protected.GiantFluct
