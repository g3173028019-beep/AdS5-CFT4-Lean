import AdS5CFT4.Moduli.D3MovingEMKinetic

/-! Actual plane two-form from a potential amplitude and its gauge
invariance; the electromagnetic principal quadratic is derived from
the original joint DBI determinant. -/
noncomputable section
namespace AdS5CFT4.Moduli.MovingScalar
open Matrix Real Finset
open scoped BigOperators
open ProbeGrad (Mat)
abbrev V3:=Fin 3→ℝ
def dot3(k a:V3):ℝ:=k 0*a 0+k 1*a 1+k 2*a 2
def norm3(a:V3):ℝ:=dot3 a a
def planeF(ω:ℝ)(k:V3)(t:ℝ)(a:V3):Mat:=
    fun i j=>Fin.cases ω k i*Fin.cases t a j-Fin.cases ω k j*Fin.cases t a i

theorem plane_two_form(ω:ℝ)(k:V3)(t:ℝ)(a:V3):isTwoForm (planeF ω k t a):=by
  intro i j;unfold planeF;ring

theorem norm3_nonneg(a:V3):0≤norm3 a:=by
  unfold norm3 dot3
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

theorem norm3_pos(a:V3)(ha:a≠0):0<norm3 a:=by
  by_contra! h
  have Q:norm3 a=0:=le_antisymm h (norm3_nonneg a)
  unfold norm3 dot3 at Q
  have h0:a 0=0:=by nlinarith [sq_nonneg (a 0),sq_nonneg (a 1),sq_nonneg (a 2)]
  have h1:a 1=0:=by nlinarith [sq_nonneg (a 0),sq_nonneg (a 1),sq_nonneg (a 2)]
  have h2:a 2=0:=by nlinarith [sq_nonneg (a 0),sq_nonneg (a 1),sq_nonneg (a 2)]
  apply ha
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem plane_gauge_invariant(ω:ℝ)(k:V3)(t c:ℝ)(a:V3):
    planeF ω k (t+ω*c) (fun i=>a i+k i*c)=planeF ω k t a:=by
  ext i j
  unfold planeF
  have C (i:Fin 4):Fin.cases (t+ω*c) (fun i=>a i+k i*c) i=
    Fin.cases t a i+Fin.cases ω k i*c:=by
    refine Fin.cases ?_ (fun _=>?_) i <;>rfl
  rw [C i,C j]
  ring

def emPoly(S ω:ℝ)(k:V3)(t:ℝ)(a:V3):ℝ:=
    (ω^2-S*norm3 k)*norm3 a+S*(dot3 k a)^2-2*ω*t*dot3 k a+t^2*norm3 k

theorem physical_EM_polynomial(S ω:ℝ)(k:V3)(t:ℝ)(a:V3):
    electricSq (planeF ω k t a)-S*magneticSq (planeF ω k t a)=emPoly S ω k t a:=by
  unfold electricSq magneticSq planeF emPoly norm3 dot3
  have C (s:ℝ)(f:V3):Fin.cases s f (1:Fin 4)=f 0 ∧
      Fin.cases s f (2:Fin 4)=f 1 ∧ Fin.cases s f (3:Fin 4)=f 2:=by
    exact ⟨rfl,rfl,rfl⟩
  rw [Fin.cases_zero,Fin.cases_zero]
  simp only [(C ω k).1,(C ω k).2.1,(C ω k).2.2,(C t a).1,(C t a).2.1,(C t a).2.2,
    Fin.cases_zero]
  ring

theorem actual_plane_gauge_quadratic(T H v κ ω:ℝ)(k:V3)(t:ℝ)(a:V3):
    emQuad T H v κ (planeF ω k t a)=
      T*κ^2/(2*sqrt (slowFactor H v))*emPoly (slowFactor H v) ω k t a:=by
  unfold emQuad
  rw [physical_EM_polynomial]

def gaussRow(ω:ℝ)(k:V3)(t:ℝ)(a:V3):ℝ:=t*norm3 k-ω*dot3 k a
def waveRow(S ω:ℝ)(k:V3)(t:ℝ)(a:V3):V3:=
    fun i=>(ω^2-S*norm3 k)*a i+(S*dot3 k a-ω*t)*k i
def planeVar(S ω:ℝ)(k:V3)(t:ℝ)(a:V3)(u:ℝ)(b:V3):ℝ:=
    u*gaussRow ω k t a+dot3 (waveRow S ω k t a) b

theorem actual_amp_expansion(S ω:ℝ)(k:V3)(t u ε:ℝ)(a b:V3):
    emPoly S ω k (t+ε*u) (fun i=>a i+ε*b i)=
      emPoly S ω k t a+2*ε*planeVar S ω k t a u b+ε^2*emPoly S ω k u b:=by
  unfold emPoly planeVar gaussRow waveRow norm3 dot3
  ring

theorem actual_em_plane_jet(T H v κ ω:ℝ)(k:V3)(t u:ℝ)(a b:V3):
    HasDerivAt (fun ε=>emQuad T H v κ (planeF ω k (t+ε*u) (fun i=>a i+ε*b i)))
      (T*κ^2/sqrt (slowFactor H v)*planeVar (slowFactor H v) ω k t a u b) 0:=by
  let S:=slowFactor H v
  let L:=T*κ^2/(2*sqrt S)
  have E:(fun ε=>emQuad T H v κ (planeF ω k (t+ε*u) (fun i=>a i+ε*b i)))=
      (fun ε=>L*(emPoly S ω k t a+2*ε*planeVar S ω k t a u b+ε^2*emPoly S ω k u b)):=by
    funext ε
    rw [actual_plane_gauge_quadratic,actual_amp_expansion]
  rw [E]
  apply HasDerivAt.congr_deriv
  · have J:=((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (planeVar S ω k t a u b)
    have K:=(hasDerivAt_pow 2 (0:ℝ)).mul_const (emPoly S ω k u b)
    exact ((J.const_add (emPoly S ω k t a)).add K).const_mul L
  · unfold L
    norm_num
    ring

#print axioms plane_gauge_invariant
#print axioms actual_plane_gauge_quadratic
#print axioms actual_em_plane_jet
end AdS5CFT4.Moduli.MovingScalar
