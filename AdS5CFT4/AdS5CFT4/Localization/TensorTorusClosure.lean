import AdS5CFT4.Localization.TensorTorusChiralVector
/-! # Actual zero-mode exterior Bianchi identity on the 6d tensor
The four-coordinate jet is the directional derivative of the fields.
All torus derivatives of zero modes are zero. The literal alternating
six-coordinate derivative tensor dH, not just formal form labels,
reduces to dF=dG=0, hence Maxwell's Bianchi and field equations. -/
open Real Matrix Finset
noncomputable section
namespace AdS5CFT4.Localization.TensorTorus
abbrev I6:=Fin 4⊕Fin 2
abbrev Jet:=Fin 4→F2

def components(F:F2):Matrix (Fin 4) (Fin 4) ℝ:=
  !![0,F 0,F 1,F 2;-F 0,0,F 5,F 4;-F 1,-F 5,0,F 3;-F 2,-F 4,-F 3,0]
theorem components_antisym(F:F2)(i j:Fin 4):components F i j= -components F j i:=by
  fin_cases i <;> fin_cases j <;> simp [components]
theorem components_add(F G:F2)(i j:Fin 4):components (F+G) i j=components F i j+components G i j:=by
  fin_cases i <;> fin_cases j <;> simp [components] <;> ring
theorem components_scale(c:ℝ)(F:F2)(i j:Fin 4):components (c•F) i j=c*components F i j:=by
  fin_cases i <;> fin_cases j <;> simp [components,Pi.smul_apply] <;> ring
def Hcomponent(H:Mixed):I6→I6→I6→ℝ
  | Sum.inl a,Sum.inl b,Sum.inr i=>components (coeff H i) a b
  | Sum.inl a,Sum.inr i,Sum.inl b=> -components (coeff H i) a b
  | Sum.inr i,Sum.inl a,Sum.inl b=>components (coeff H i) a b
  | _,_,_=>0
def DH(F G:Jet):I6→I6→I6→I6→ℝ
  | Sum.inl i,a,b,c=>Hcomponent (F i,G i) a b c
  | Sum.inr _,_,_,_=>0
def dH(F G:Jet)(a b c d:I6):ℝ:=
  DH F G a b c d-DH F G b a c d+DH F G c a b d-DH F G d a b c
def dF(F:Jet)(i j k:Fin 4):ℝ:=components (F i) j k-components (F j) i k+components (F k) i j
theorem actual_dH(F G:Jet):
    (∀a b c d,dH F G a b c d=0)↔(∀i j k,dF F i j k=0)∧(∀i j k,dF G i j k=0):=by
  constructor
  · intro H
    constructor
    · intro i j k
      simpa [dH,DH,Hcomponent,coeff,dF] using H (.inl i) (.inl j) (.inl k) (.inr 0)
    · intro i j k
      simpa [dH,DH,Hcomponent,coeff,dF] using H (.inl i) (.inl j) (.inl k) (.inr 1)
  · rintro ⟨HF,HG⟩ a b c d
    cases a <;>cases b <;>cases c <;>cases d <;> simp [dH,DH,Hcomponent]
    case inl.inl.inl.inr p q r i =>
      fin_cases i
      · simpa [coeff,dF] using HF p q r
      · simpa [coeff,dF] using HG p q r
    case inl.inl.inr.inl p q i r =>
      fin_cases i
      · simp [coeff];have E:=HF p q r;unfold dF at E;linarith only [E]
      · simp [coeff];have E:=HG p q r;unfold dF at E;linarith only [E]
    case inl.inr.inl.inl p i q r =>
      fin_cases i
      · simp [coeff];have E:=HF p q r;unfold dF at E;linarith only [E]
      · simp [coeff];have E:=HG p q r;unfold dF at E;linarith only [E]
    case inr.inl.inl.inl i p q r =>
      fin_cases i
      · simp [coeff];have E:=HF p q r;unfold dF at E;linarith only [E]
      · simp [coeff];have E:=HG p q r;unfold dF at E;linarith only [E]

theorem dF_dual(x y:ℝ)(F:Jet)(i j k:Fin 4):
      dF (fun i↦dual x y (F i)) i j k=x*dF F i j k+y*dF (fun i↦star4 (F i)) i j k:=by
  simp only [dF,dual,components_add,components_scale]
  ring
theorem maxwell_equations(x y:ℝ)(Y:0<y)(F:Jet):
    (∀a b c d,dH F (fun i↦dual x y (F i)) a b c d=0)↔
    (∀i j k,dF F i j k=0)∧(∀i j k,dF (fun i↦star4 (F i)) i j k=0):=by
  rw [actual_dH]
  constructor
  · rintro ⟨A,B⟩
    refine ⟨A,?_⟩
    intro i j k
    have H:=B i j k
    rw [dF_dual,A, mul_zero,zero_add] at H
    exact (mul_eq_zero.mp H).resolve_left Y.ne'
  · rintro ⟨A,B⟩
    exact ⟨A,fun i j k↦by rw [dF_dual,A,B,mul_zero,mul_zero,add_zero]⟩

/-- Actual derivatives of the zero-mode external fields, not a formal
polynomial substitution. At a point p each coordinate line is differentiable. -/
def axis(i:Fin 4):X4:=fun j↦if j=i then 1 else 0
def jet(f:X4→F2)(p:X4):Jet:=fun i j↦deriv (fun t:ℝ↦f (p+t•axis i) j) 0
theorem actual_dual_jet(x y:ℝ)(f:X4→F2)(p:X4)
    (D:∀i j,DifferentiableAt ℝ (fun t:ℝ↦f (p+t•axis i) j) 0):
    jet (fun z↦dual x y (f z)) p=(fun i↦dual x y (jet f p i)):=by
  ext i j
  have P(l:Fin 6):HasDerivAt (fun t:ℝ↦f (p+t•axis i) l) (jet f p i l) 0:=(D i l).hasDerivAt
  have Q(l m:Fin 6)(c:ℝ):HasDerivAt (fun t:ℝ↦x*f (p+t•axis i) l+c*f (p+t•axis i) m)
      (x*jet f p i l+c*jet f p i m) 0:=(P l).const_mul x |>.fun_add ((P m).const_mul c)
  fin_cases j
  · simpa [jet,dual,star4,Pi.smul_apply] using (Q 0 3 y).deriv
  · simpa [jet,dual,star4,Pi.smul_apply,mul_neg,neg_mul] using (Q 1 4 (-y)).deriv
  · simpa [jet,dual,star4,Pi.smul_apply] using (Q 2 5 y).deriv
  · simpa [jet,dual,star4,Pi.smul_apply,mul_neg,neg_mul] using (Q 3 0 (-y)).deriv
  · simpa [jet,dual,star4,Pi.smul_apply] using (Q 4 1 y).deriv
  · simpa [jet,dual,star4,Pi.smul_apply,mul_neg,neg_mul] using (Q 5 2 (-y)).deriv
theorem actual_fields(x y:ℝ)(Y:0<y)(f:X4→F2)(p:X4)
    (D:∀i j,DifferentiableAt ℝ (fun t:ℝ↦f (p+t•axis i) j) 0):
    (∀a b c d,dH (jet f p) (jet (fun z↦dual x y (f z)) p) a b c d=0)↔
    (∀i j k,dF (jet f p) i j k=0)∧(∀i j k,dF (fun i↦star4 (jet f p i)) i j k=0):=by
  rw [actual_dual_jet x y f p D,maxwell_equations x y Y]
#print axioms actual_dH
#print axioms actual_dual_jet
#print axioms actual_fields
end AdS5CFT4.Localization.TensorTorus
