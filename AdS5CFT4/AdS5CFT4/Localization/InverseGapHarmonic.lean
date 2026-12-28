import AdS5CFT4.Localization.InverseGapVandermonde
/-! # Actual Vandermonde harmonicity and score norm at regular configurations
Every incident unoriented edge is reindexed exactly once by the
other colour. The two polynomial derivative formulas and the
proved distinct-triple cyclic cancellation give the Laplacian
zero and the inverse-square-gap readout of the gradient norm.
-/
noncomputable section
open Real MvPolynomial Finset
namespace AdS5CFT4.Localization.InverseGap
open MatrixStein

theorem incident{N:ℕ}(i:Fin N)(g:Fin N→ℝ):
    (∑p∈edges N,if p.1=i then g p.2 else if p.2=i then g p.1 else 0)=
      ∑j:Fin N,if j=i then 0 else g j:=by
  unfold edges
  rw [sum_filter,Fintype.sum_prod_type]
  have E(a d:Fin N):
    (if a < d then if a=i then g d else if d=i then g a else 0 else 0)=
      (if a=i∧i < d then g d else 0)+(if d=i∧a < i then g a else 0):=by
    by_cases A:a=i
    · subst a
      by_cases B:d=i
      · subst d;simp
      · simp [B]
    · by_cases B:d=i
      · subst d;simp [A]
      · simp [A,B]
  simp_rw [E,sum_add_distrib]
  have A:(∑a:Fin N,∑d:Fin N,if a=i∧i < d then g d else 0)=
      ∑d:Fin N,if i < d then g d else 0:=by
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    by_cases D:i < d
    · simp [D]
    · simp [D]
  have B:(∑a:Fin N,∑d:Fin N,if d=i∧a < i then g a else 0)=
      ∑a:Fin N,if a < i then g a else 0:=by
    apply sum_congr rfl
    intro a _
    by_cases A:a < i
    · simp [A]
    · simp [A]
  rw [A,B,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with H|rfl|H
  · simp [H,not_lt_of_ge H.le,H.ne']
  · simp
  · simp [H,not_lt_of_ge H.le,H.ne]

theorem edge_score{N:ℕ}(x:Fin N→ℝ)(i:Fin N)(p:Fin N×Fin N)(P:p∈edges N):
    score i x p=if p.1=i then r x i p.2 else if p.2=i then r x i p.1 else 0:=by
  have E:=edges_lt p P
  by_cases A:p.1=i
  · subst i
    simp only [score,sgn,E.ne,if_false,if_true,zero_sub,r]
    rw [show x p.1-x p.2= -(x p.2-x p.1) by ring,inv_neg]
    simp [div_eq_mul_inv]
  · by_cases B:p.2=i
    · subst i;simp [score,sgn,E.ne',A,r,div_eq_mul_inv]
    · simp [score,sgn,A,B,Ne.symm A,Ne.symm B]

theorem score_sum{N:ℕ}(x:Fin N→ℝ)(i:Fin N):
    (∑p∈edges N,score i x p)=b x i:=by
  calc
    _=∑p∈edges N,if p.1=i then r x i p.2 else if p.2=i then r x i p.1 else 0:=
      sum_congr rfl (fun p P↦edge_score x i p P)
    _=_:=by
      rw [incident i (r x i)]
      unfold b
      apply sum_congr rfl
      intro j _
      by_cases H:j=i
      · subst j;simp
      · simp [H]

theorem score_squares{N:ℕ}(x:Fin N→ℝ)(i:Fin N):
    (∑p∈edges N,(score i x p)^2)=h x i:=by
  calc
    _=∑p∈edges N,if p.1=i then (r x i p.2)^2 else if p.2=i then (r x i p.1)^2 else 0:=by
      apply sum_congr rfl
      intro p P
      rw [edge_score x i p P]
      split  <;>simp_all
    _=_:=by
      rw [incident i (fun j↦(r x i j)^2)]
      unfold h
      apply sum_congr rfl
      intro j _
      by_cases H:j=i
      · subst j;simp
      · simp [H]

theorem grad_actual{N:ℕ}{x:Fin N→ℝ}(H:Function.Injective x)(i:Fin N):
    eval x (pderiv i (delta N))=eval x (delta N)*b x i:=by rw [delta_first H,score_sum]

theorem lap_component{N:ℕ}{x:Fin N→ℝ}(H:Function.Injective x)(i:Fin N):
    eval x (pderiv i (pderiv i (delta N)))=
      eval x (delta N)*((b x i)^2-h x i):=by rw [delta_second H,score_sum,score_squares]

theorem lap_zero{N:ℕ}{x:Fin N→ℝ}(H:Function.Injective x):
    ∑i:Fin N,eval x (pderiv i (pderiv i (delta N)))=0:=by
  simp_rw [lap_component H,←mul_sum,sum_sub_distrib,triple_cancellation H,sub_self,mul_zero]

theorem grad_squares{N:ℕ}{x:Fin N→ℝ}(H:Function.Injective x):
    (∑i:Fin N,(eval x (pderiv i (delta N)))^2)=weylWeight x*∑i:Fin N,h x i:=by
  simp_rw [grad_actual H,mul_pow,←mul_sum,triple_cancellation H]
  rw [←map_pow]
  change eval x (z N)*_=_
  rw [z_eval]
#print axioms lap_zero
#print axioms grad_squares
end AdS5CFT4.Localization.InverseGap
