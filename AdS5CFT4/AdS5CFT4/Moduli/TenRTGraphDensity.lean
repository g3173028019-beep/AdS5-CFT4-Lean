import AdS5CFT4.Moduli.TenRTGraphGeometry
/-! Pointwise area density of actual IIB graph with internal
height variation. Its positive angular correction has the
specific LLM-independent coefficient z⁻². Area equality holds
exactly when all five internal height derivatives vanish. -/
noncomputable section
namespace AdS5CFT4.Moduli.TenRT
open Matrix Finset Real
open scoped BigOperators
def extSq(p:P3):ℝ:=∑i,p i^2
def intSq(q:P5):ℝ:=∑i,q i^2
def density5(L z:ℝ)(p:P3):ℝ:=L^3/z^3*sqrt (1+extSq p)
def density10(L z:ℝ)(p:P3)(q:P5):ℝ:=L^8/z^3*sqrt (1+extSq p+intSq q/z^2)

theorem ext_nonneg(p:P3):0≤extSq p:=sum_nonneg (fun _ _=>sq_nonneg _)
theorem int_nonneg(q:P5):0≤ intSq q:=sum_nonneg (fun _ _=>sq_nonneg _)

theorem true_det10 {L z:ℝ}(Lp:0<L)(zp:0<z)(ω:FiveSphere)(E:AngularFrame ω)(p:P3)(q:P5):
    (graphGram L z ω E p q).det=(L^8/z^3)^2*(1+extSq p+intSq q/z^2):=by
  have A:coefficient L z≠0:=by unfold coefficient;positivity
  have B:L^2≠0:=by positivity
  have N:∀i,baseline L z i≠0:=by intro i;cases i <;>simp [baseline,A,B]
  rw [genuine_graph_gram,rank_det _ _ _ N,Fintype.prod_sum_type,Fintype.sum_sum_type]
  simp only [baseline,combined,Sum.elim_inl,Sum.elim_inr,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have e:(∑i:Fin 3,p i^2/coefficient L z)=extSq p/coefficient L z:=by rw [extSq,Finset.sum_div]
  have i:(∑i:Fin 5,q i^2/L^2)=intSq q/L^2:=by rw [intSq,Finset.sum_div]
  rw [e,i]
  unfold coefficient
  field_simp [Lp.ne',zp.ne'] <;>ring

theorem true_det5 {L z:ℝ}(Lp:0<L)(zp:0<z)(p:P3):
    (graphGram5 L z p).det=(L^3/z^3)^2*(1+extSq p):=by
  have A:coefficient L z≠0:=by unfold coefficient;positivity
  rw [genuine_graph_gram5,rank_det _ _ _ (fun _=>A)]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have e:(∑i:Fin 3,p i^2/coefficient L z)=extSq p/coefficient L z:=by rw [extSq,Finset.sum_div]
  rw [e]
  unfold coefficient
  field_simp [Lp.ne',zp.ne'] <;>ring

theorem actual_area10 {L z:ℝ}(Lp:0<L)(zp:0<z)(ω:FiveSphere)(E:AngularFrame ω)(p:P3)(q:P5):
    sqrt (graphGram L z ω E p q).det=density10 L z p q:=by
  rw [true_det10 Lp zp]
  unfold density10
  rw [sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]

theorem actual_area5 {L z:ℝ}(Lp:0<L)(zp:0<z)(p:P3):
    sqrt (graphGram5 L z p).det=density5 L z p:=by
  rw [true_det5 Lp zp]
  unfold density5
  rw [sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]

theorem area_comparison {L z:ℝ}(Lp:0<L)(zp:0<z)(p:P3)(q:P5):
    L^5*density5 L z p≤density10 L z p q:=by
  unfold density5 density10
  rw [←mul_assoc,show L^5*(L^3/z^3)=L^8/z^3 by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sqrt_le_sqrt
  linarith [div_nonneg (int_nonneg q) (sq_nonneg z)]

theorem area_equality_iff {L z:ℝ}(Lp:0<L)(zp:0<z)(p:P3)(q:P5):
    density10 L z p q=L^5*density5 L z p ↔ ∀i,q i=0:=by
  constructor
  · intro h
    have E:sqrt (1+extSq p+intSq q/z^2)=sqrt (1+extSq p):=by
      apply mul_left_cancel₀ (show L^8/z^3≠0 by positivity)
      simpa only [density10,density5,←mul_assoc,show L^5*(L^3/z^3)=L^8/z^3 by ring] using h
    have s₁:0≤1+extSq p+intSq q/z^2:=by
      linarith [ext_nonneg p,div_nonneg (int_nonneg q) (sq_nonneg z)]
    have s₂:0≤1+extSq p:=by linarith [ext_nonneg p]
    have X:=congrArg (fun x:ℝ=>x^2) E
    rw [sq_sqrt s₁,sq_sqrt s₂] at X
    have zq:intSq q=0:=by
      have zq':intSq q/z^2=0:=by linarith
      exact (div_eq_zero_iff.mp zq').resolve_right (pow_ne_zero _ zp.ne')
    intro i
    have E₁:q i^2≤ intSq q:=by
      unfold intSq
      exact single_le_sum (fun j _=>sq_nonneg _) (mem_univ i)
    nlinarith [sq_nonneg (q i)]
  · intro q0
    have e:intSq q=0:=by simp [intSq,q0]
    simp [density10,density5,e]
    ring

#print axioms actual_area10
#print axioms actual_area5
#print axioms area_comparison
#print axioms area_equality_iff
end AdS5CFT4.Moduli.TenRT
