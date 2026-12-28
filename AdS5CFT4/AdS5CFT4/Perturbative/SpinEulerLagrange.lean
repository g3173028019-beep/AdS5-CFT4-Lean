import AdS5CFT4.Perturbative.BlochSymplectic
import AdS5CFT4.Perturbative.SpinStringCanonical

/-! # The Landau–Lifshitz equation from the matched Berry–Dirichlet density

Differentiate both pieces on a genuine first variation, keep the derivative
of the temporal Hopf phase and the spatial derivative of the Dirichlet
boundary work. The residual tests *all* tangent variations by the explicit
Pauli lift. With reflected-ket orientation its strong equation is
∂ₛn=−(1/(8π²)) n×∂ₓ²n for unit-period space in slow time s=λt/J².
It is the leading effective equation, not the exact finite-coupling string.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.LongWave
open Complex Finset Matrix
open scoped BigOperators ComplexConjugate Matrix
set_option linter.unusedSimpArgs false

def densityLL (k : ℝ) (u y : Spinor) (nx : SpinVector) := (sip u y).im-k*dp nx nx
def force (k : ℝ) (n nt nxx : SpinVector) : SpinVector :=
  fun j=>(nt ⨯₃ n) j/2+2*k*nxx j

theorem derivative_dp {a b : ℝ→SpinVector} {x : ℝ} {p q : SpinVector}
    (A : ∀i,HasDerivAt (fun t=>a t i) (p i) x) (B : ∀i,HasDerivAt (fun t=>b t i) (q i) x) :
    HasDerivAt (fun t=>dp (a t) (b t)) (dp p (b x)+dp (a x) q) x := by
  simp only [dp,←Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun i _=>(A i).mul (B i))

theorem density_deriv {u y : ℝ→Spinor} {nx : ℝ→SpinVector} {x : ℝ} {w m : Spinor}
    {nxw : SpinVector} (k : ℝ) (du : ∀ b,HasDerivAt (fun t=>u t b) (w b) x)
    (dy : ∀ b,HasDerivAt (fun t=>y t b) (m b) x)
    (dn : ∀ i,HasDerivAt (fun t=>nx t i) (nxw i) x) :
    HasDerivAt (fun t=>densityLL k (u t) (y t) (nx t))
      ((sip w (y x)+sip (u x) m).im-k*(dp nxw (nx x)+dp (nx x) nxw)) x := by
  exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (pair_deriv du dy)).sub
    ((derivative_dp dn dn).const_mul k)

theorem triple_cycle (n a b : SpinVector) : trp n a b=dp a (b ⨯₃ n) := by
  simp [trp,dp,cross_apply,Fin.sum_univ_three];ring

theorem boundary_variation (k : ℝ) (u w y m : Spinor) (nx nw' nxx : SpinVector)
    (hu : mag u=1) (hw : (sip u w).re=0) (hy : (sip u y).re=0) :
    (sip w y+sip u m).im-k*(dp nw' nx+dp nx nw')-(sip y w+sip u m).im+
      2*k*(dp (dbloch u w) nxx+dp nw' nx)=
    dp (dbloch u w) (force k (bloch u) (dbloch u y) nxx) := by
  have e :=cartan u w y m hu hw hy
  rw [triple_cycle] at e
  simp only [dp,Fin.sum_univ_three,force] at *
  linear_combination e

theorem cross_detect (n f : SpinVector) (hf : ∀ q,dp n q=0→dp q f=0) : n ⨯₃ f=0 := by
  have A :=hf ![0,-n 2,n 1] (by simp [dp,Fin.sum_univ_three];ring)
  have B :=hf ![n 2,0,-n 0] (by simp [dp,Fin.sum_univ_three];ring)
  have C :=hf ![-n 1,n 0,0] (by simp [dp,Fin.sum_univ_three];ring)
  simp [dp,Fin.sum_univ_three] at A B C
  funext i;fin_cases i <;> simp [cross_apply] <;> first | linear_combination A | linear_combination B | linear_combination C

theorem cross2 (n v : SpinVector) (j : Fin 3) :
    ((n ⨯₃ v) ⨯₃ n) j=dp n n*v j-dp n v*n j := by
  fin_cases j <;> simp [dp,cross_apply,Fin.sum_univ_three] <;> ring

theorem force_cross (k : ℝ) (n v q : SpinVector) (j : Fin 3) :
    2*(n ⨯₃ (force k n v q)) j=dp n n*v j-dp n v*n j+4*k*(n ⨯₃ q) j := by
  fin_cases j <;> simp [dp,force,cross_apply,Fin.sum_univ_three] <;> ring

theorem strong_equation (k : ℝ) (u y : Spinor) (q : SpinVector) (hu : mag u=1) (hy : (sip u y).re=0) :
    (∀ w : Spinor,(sip u w).re=0→dp (dbloch u w) (force k (bloch u) (dbloch u y) q)=0) ↔
    (∀ j,dbloch u y j= -(4*k)*(bloch u ⨯₃ q) j) := by
  let n:=bloch u
  let v:=dbloch u y
  let f:=force k n v q
  have unit : dp n n=1:=by simp [n,lift_length,hu]
  have tan : dp n v=0:=by simp [n,v,tangent_radius,hy]
  have algebra (j : Fin 3) : 2*(n ⨯₃ f) j=v j+4*k*(n ⨯₃ q) j := by simpa [f,unit,tan] using force_cross k n v q j
  constructor
  · intro test
    have V : ∀ h,dp n h=0→dp h f=0 := by
      intro h hh
      obtain ⟨w,p,e⟩:=all_tangents u hu h hh
      rw [←e];exact test w (by rw [p];rfl)
    have z:=cross_detect n f V
    intro j
    have eq:=algebra j
    rw [z] at eq
    change 2*0=v j+4*k*(n ⨯₃ q) j at eq
    change v j=_
    linear_combination -eq
  · intro dyn w hw
    have z : n ⨯₃ f=0 := by
      funext j
      have e:=dyn j; have g:=algebra j
      change v j= - (4*k)*(n ⨯₃ q) j at e
      change (n ⨯₃ f) j=0
      linarith
    have para (j : Fin 3) : f j=dp n f*n j := by
      have e:=cross2 n f j
      rw [z,unit] at e
      exact sub_eq_zero.mp (by simpa using e.symm)
    have tangent:=tangent_radius u w
    simp only [hu,hw,mul_zero] at tangent
    change dp (dbloch u w) f=0
    calc
      _ = ∑ i,(dbloch u w i)*(dp n f*n i) := Finset.sum_congr rfl (fun i _=>congrArg (dbloch u w i * ·) (para i))
      _ = (dp n f)*dp n (dbloch u w) := by change _=(dp n f)*(∑ i,n i*dbloch u w i);rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
      _ = 0 := by rw [tangent,mul_zero]

end AdS5CFT4.Perturbative.LongWave
#print axioms AdS5CFT4.Perturbative.LongWave.density_deriv
#print axioms AdS5CFT4.Perturbative.LongWave.strong_equation
