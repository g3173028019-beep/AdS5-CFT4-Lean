import AdS5CFT4.Localization.MatrixWords
/-! # Canonically normalized finite-N SU(N) quadratic primary
Subtract the trace mode first, then the sphere one-point function.
The variance comes from the measured fourth colour moments, not from a
guess of independent eigenvalues. -/
open Real MeasureTheory Finset MvPolynomial
noncomputable section
namespace AdS5CFT4.Localization.ChiralQuadratic
open MatrixWords MatrixStein MatrixLoop MatrixVectorField MassRadius MassPairs

def d (N : ℕ) := (N:ℝ)^2-1
def Q {N} (x : cartan N) := ∑i,(traceFree x i)^2
def c (N : ℕ) := -(1/(N:ℝ))
def poly (N : ℕ) := T N 2+C (c N)*(T N 1)^2

theorem projected {N : ℕ} (n : 0<N) (x : cartan N) : Q x=R x-(traceX x)^2/N := by
  have n0 : (N:ℝ)≠0 := by exact_mod_cast n.ne'
  have F (i : Fin N) : (x i-(traceX x)/N)^2=(x i)^2+(-2*traceX x/N)*x i+(traceX x/N)^2 := by ring
  change (∑i,(x i-traceX x/N)^2)=_
  simp only [F,sum_add_distrib,←Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change R x+(-2*traceX x/N)*traceX x+_ = _
  field_simp <;> ring

theorem actual {N : ℕ} (n : 0<N) (x : cartan N) : eval x (poly N)=Q x := by
  rw [projected n]
  simp [poly,T,c,R,traceX];ring

theorem moments {N : ℕ} (n : 0<N) : W (poly N)=d N ∧ W (poly N^2)=d N*(d N+2) := by
  have n0 : (N:ℝ)≠0 := by exact_mod_cast n.ne'
  have P : poly N=word N [2]+C (c N)*word N [1,1] := by simp [poly,pow_two]
  have P2 : poly N^2=word N [2,2]+C (2*c N)*word N [2,1,1]+C ((c N)^2)*word N [1,1,1,1] := by
    simp [poly,map_mul,map_pow,show (C (2:ℝ):Poly N)=2 from map_ofNat _ _];ring
  constructor
  · rw [P,W_add,W_Cmul]
    change moment N [2]+c N*moment N [1,1]=_
    norm_num [computed,cost,calcMoment,merges,Finset.sum_range_succ,c,d]
    field_simp <;> ring
  · rw [P2,W_add,W_add,W_Cmul,W_Cmul]
    change moment N [2,2]+(2*c N)*moment N [2,1,1]+(c N)^2*moment N [1,1,1,1]=_
    norm_num [computed,cost,calcMoment,merges,Finset.sum_range_succ,c,d]
    field_simp <;> ring

def normal (N : ℕ) (x : cartan N) := (Q x-d N)/√(2*d N)
theorem unit {N : ℕ} (n : 2≤N) :
    (∫ x,(normal N x)^2 ∂weylMeasure N)/partition N=1 ∧
    (∫ x,normal N x ∂weylMeasure N)/partition N=0 := by
  have pn : 0<N := by omega
  have dpos : 0<d N := by
    have hn : (2:ℝ)≤N := by exact_mod_cast n
    unfold d;nlinarith
  have V := moments pn
  let base : Poly N := poly N + C (-d N)*1
  have B : W base=0 := by dsimp only [base]; rw [W_add,W_Cmul,V.1,W_one];ring
  have E : base^2=poly N^2+C (-2*d N)*poly N+C ((d N)^2)*1 := by
    dsimp [base];simp [map_mul,map_neg,map_pow,show (C (2:ℝ):Poly N)=2 from map_ofNat _ _];ring
  have S : W (base^2)=2*d N := by rw [E,W_add,W_add,W_Cmul,W_Cmul,W_one,V.1,V.2];ring
  have ev (x : cartan N) : eval x base=Q x-d N := by simp [base,actual pn];ring
  rw [measured] at B S
  simp only [map_pow,ev] at B S
  constructor
  · simp only [normal,div_pow,integral_div,Real.sq_sqrt (by positivity : 0≤2*d N)]
    rw [div_right_comm,S,div_self (by positivity)]
  · simp only [normal,integral_div]
    rw [div_right_comm,B,zero_div]

#print axioms unit
end AdS5CFT4.Localization.ChiralQuadratic

