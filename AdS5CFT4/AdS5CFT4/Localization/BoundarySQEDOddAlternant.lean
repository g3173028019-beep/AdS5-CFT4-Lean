import AdS5CFT4.Localization.BoundarySQEDOddInner
/-! Compress the actual odd-flavor boundary node residue sum as
one column replacement of a true Vandermonde matrix. This is the
mechanism by which the outer Weyl Gaussian can be evaluated; no
assumed quiver Cauchy integral. -/
noncomputable section
open Real Finset Matrix Polynomial
namespace AdS5CFT4.Localization.BoundarySQED
def readVal {n:ℕ}(m:ℕ)(b:Fin n→ℝ)(i:Fin n):ℝ:=(v b i)^m/b i
def replaced (m:ℕ)(b:Fin (2*m+1)→ℝ):Matrix (Fin (2*m+1)) (Fin (2*m+1)) ℝ:=
  (vandermonde (v b)).updateCol (Fin.last (2*m)) (readVal m b)
theorem replace_exact(m:ℕ){b:Fin (2*m+1)→ℝ}(B:∀i,0<b i)(D:Function.Injective b):
    (replaced m b).det=(∑i,coeff m b i/b i)*(vandermonde (v b)).det:=by
  let P:ℝ[X]:=Lagrange.interpolate univ (v b) (readVal m b)
  have I:Set.InjOn (v b) (↑(univ:Finset (Fin (2*m+1)))) :=(v_injective B D).injOn
  have Hd:P.degree<(2*m+1:ℕ):=by
    simpa [P] using Lagrange.degree_interpolate_lt (readVal m b) I
  have Hn:P.natDegree<2*m+1:=by
    by_cases E:P=0
    · rw [E,natDegree_zero];omega
    · exact (natDegree_lt_iff_degree_lt E).2 Hd
  have Ev (i:Fin (2*m+1)):P.eval (v b i)=readVal m b i:=
    Lagrange.eval_interpolate_at_node _ I (mem_univ i)
  have E:readVal m b=fun i↦∑j:Fin (2*m+1),P.coeff j • (vandermonde (v b)) i j:=by
    funext i
    rw [←Ev,Polynomial.eval_eq_sum_range' Hn,←Fin.sum_univ_eq_sum_range]
    simp [Matrix.vandermonde_apply,smul_eq_mul]
  unfold replaced
  rw [E,det_updateCol_sum,smul_eq_mul]
  have K:=Lagrange.coeff_eq_sum I (show P.degree<((univ:Finset (Fin (2*m+1))).card:ℕ) by simpa)
  simp only [card_univ,Fintype.card_fin,Nat.add_sub_cancel] at K
  rw [show ((Fin.last (2*m)):ℕ)=2*m by rfl,K]
  congr 1
  apply sum_congr rfl;intro i _
  rw [Ev]
  unfold coeff readVal Lagrange.nodalWeight
  rw [prod_inv_distrib]
  ring
#print axioms replace_exact
end AdS5CFT4.Localization.BoundarySQED
