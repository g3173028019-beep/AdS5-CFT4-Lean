import AdS5CFT4.Protected.RoundFiveMoments
/-! Actual six-real-component tangent projector and the
linear defect insertion of the ordinary Neumann string.
Use the round S⁵ variable rather than fixing a BPS pole.
For one selected highest-weight null polarization, all degrees
are represented by the actual harmonic (x₀+i x₁)^k. -/
noncomputable section
open Real Complex
open scoped BigOperators ComplexConjugate
namespace AdS5CFT4.Localization.OrdinaryLine
open AdS5CFT4.Protected.RoundFive
abbrev Point:=Fin 6→ℝ
def realPoint(s:S):Point:=![(s.val 0).re,(s.val 0).im,(s.val 1).re,(s.val 1).im,(s.val 2).re,(s.val 2).im]
def pol : Fin 6→ℂ:=![1,Complex.I,0,0,0,0]
def base(x:Point):ℂ:=(x 0:ℂ)+Complex.I*(x 1:ℂ)
def field(k:ℕ)(x:Point):ℂ:=base x^k
def unitSq(x:Point):ℝ:=∑i,x i^2
def radial(x:Point)(g:Fin 6→ℂ):ℂ:=∑i,(x i:ℂ)*g i
def proj(x:Point)(i j:Fin 6):ℝ:=(if i=j then 1 else 0)-x i*x j
def grad(k:ℕ)(x:Point)(i:Fin 6):ℂ:=(k:ℂ)*base x^(k-1)*pol i
def projected(k:ℕ)(x:Point)(i:Fin 6):ℂ:=grad k x i-(x i:ℂ)*radial x (grad k x)

theorem realPoint_unit(s:S):unitSq (realPoint s)=1:=by
  have H:=mem_sphere_zero_iff_norm.mp s.property
  have K:=EuclideanSpace.norm_sq_eq s.val
  rw [H,one_pow] at K
  rw [Fin.sum_univ_three] at K
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at K
  simp [unitSq,realPoint,Fin.sum_univ_six]
  nlinarith [K]

theorem base_read(s:S):base (realPoint s)=s.val 0:=by
  apply Complex.ext <;> simp [base,realPoint,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]

def direction(i:Fin 6)(x:Point)(t:ℝ):Point:=fun j=>x j+(if j=i then t else 0)
theorem actual_direction(i:Fin 6)(x:Point)(t:ℝ):base (direction i x t)=base x+(t:ℂ)*pol i:=by
  fin_cases i <;> simp [base,direction,pol] <;> ring

/-- The literal directional source is a polynomial; compute
its actual first coefficient by polynomial differentiation. -/
def sourcePolynomial(k:ℕ)(x:Point)(i:Fin 6):Polynomial ℂ:=
  (Polynomial.C (base x)+Polynomial.C (pol i)*Polynomial.X)^k
theorem source_eval(k:ℕ)(x:Point)(i:Fin 6)(t:ℝ):
    (sourcePolynomial k x i).eval (t:ℂ)=field k (direction i x t):=by
  rw [field,actual_direction]
  simp [sourcePolynomial]
  ring
theorem actual_vertex(k:ℕ)(x:Point)(i:Fin 6):
    (Polynomial.derivative (sourcePolynomial (k+1) x i)).eval 0=grad (k+1) x i:=by
  simp [sourcePolynomial,Polynomial.derivative_pow,Polynomial.derivative_mul,grad]

theorem radial_read(k:ℕ)(x:Point):radial x (grad (k+1) x)=((k:ℂ)+1)*field (k+1) x:=by
  unfold radial grad field base pol
  simp [Fin.sum_univ_succ,pow_succ' ((x 0:ℂ)+Complex.I*(x 1:ℂ))]
  ring

theorem ambient_norm(k:ℕ)(x:Point):
    (∑i, normSq (grad (k+1) x i))=2*((k:ℝ)+1)^2*normSq (field k x):=by
  have H:normSq ((k+1:ℕ):ℂ)=((k:ℝ)+1)^2:=by
    rw [←Complex.ofReal_natCast,normSq_ofReal];push_cast;ring
  unfold grad field
  simp only [Nat.succ_sub_one,normSq_mul,H,Finset.mul_sum]
  simp [Fin.sum_univ_six,pol,Complex.normSq_I]
  ring

theorem projector_trace(x:Point)(U:unitSq x=1):(∑i:Fin 6,proj x i i)=5:=by
  simp [proj,←sq,Finset.sum_sub_distrib]
  change (6:ℝ)-unitSq x=5
  rw [U];norm_num

theorem projected_read(k:ℕ)(x:Point)(i:Fin 6):
    projected k x i=∑j:Fin 6,(proj x i j:ℂ)*grad k x j:=by
  have H:(∑j:Fin 6,(if i=j then (1:ℂ) else 0)*grad k x j)=grad k x i:=by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ N;simp [Ne.symm N]
    · simp
  unfold projected radial
  rw [Finset.mul_sum,←H,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold proj
  by_cases Q:i=j <;> simp [Q] <;> ring

theorem project_norm(x:Point)(g:Fin 6→ℂ)(U:unitSq x=1):
    (∑i,normSq (g i-(x i:ℂ)*radial x g))=(∑i,normSq (g i))-normSq (radial x g):=by
  let R:=radial x g
  have E(i:Fin 6):normSq (g i-(x i:ℂ)*R)=normSq (g i)+(x i)^2*normSq R-2*x i*(g i*conj R).re:=by
    rw [normSq_sub,normSq_mul,normSq_ofReal,map_mul,Complex.conj_ofReal]
    simp [Complex.mul_re];ring
  have W:(∑i:Fin 6,x i*(g i*conj R).re)=normSq R:=by
    calc _=(∑i:Fin 6,((x i:ℂ)*g i*conj R).re):=by
             apply Finset.sum_congr rfl;intro i _;simp [Complex.mul_re];ring
         _=((∑i:Fin 6,(x i:ℂ)*g i)*conj R).re:=by rw [←Complex.re_sum,←Finset.sum_mul]
         _=_:=by change (R*conj R).re=_;rw [mul_comm,←normSq_eq_conj_mul_self];simp
  change (∑i:Fin 6,normSq (g i-(x i:ℂ)*R))=_
  simp_rw [E]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul]
  have A:(∑i:Fin 6,2*x i*(g i*conj R).re)=2*normSq R:=by simp_rw [mul_assoc,←Finset.mul_sum,W]
  rw [show (∑i:Fin 6,x i^2)=1 from U,A]
  ring

theorem gradient_norm(k:ℕ)(s:S):
    (∑i:Fin 6,normSq (projected (k+1) (realPoint s) i))=
    2*((k:ℝ)+1)^2*normSq (field k (realPoint s))-
    ((k:ℝ)+1)^2*normSq (field (k+1) (realPoint s)):=by
  unfold projected
  rw [project_norm _ _ (realPoint_unit s),ambient_norm,radial_read,normSq_mul,
    show ((k:ℂ)+1)=(((k:ℝ)+1):ℂ) by push_cast;rfl]
  rw [←Complex.ofReal_one,←Complex.ofReal_add,normSq_ofReal]
  ring

#print axioms actual_vertex
#print axioms projector_trace
#print axioms project_norm
#print axioms gradient_norm
end AdS5CFT4.Localization.OrdinaryLine
