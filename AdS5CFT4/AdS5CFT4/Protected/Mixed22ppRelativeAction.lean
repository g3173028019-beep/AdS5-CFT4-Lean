import AdS5CFT4.Protected.MixedQuarticAbsolute

/-! All relative kinetic/cubic normalization factors of the
22pp tree in one source convention, independently checked from
Uruchurtu Eq.(27),(28) (rescaled fields). A is the D3 EH coefficient.
The original scalar kinetic is A/4, vector A/2 times F²,
and spin-two derivative kinetic A/4. The original labelled cubic
coefficients follow from the source's ordered terms; all
field-rescaling factors are shown.

Scalar and vector unit operators use -□+m² and -div F+m² A.
The independently verified tensor local operator has leading
-□/2, so the canonical tensor inverse contributes one factor 1/2
when contracted with the doubled matter tensor. Euclidean Gaussian
elimination and W=−S_E cancel the negative sign of the exchange;
the true quartic direct action retains −A. These are local source
normalizations; no claim of a common Mellin contour. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedQuartic.RelativeAction
open Real

def scalarScale(A:ℝ):ℝ:=sqrt (2/A)
def vectorScale(A:ℝ):ℝ:=sqrt (1/(2*A))
def tensorScale(A:ℝ):ℝ:=sqrt (2/A)
lemma s_sq{A:ℝ}(hA:0<A):scalarScale A^2=2/A:=sq_sqrt (by positivity)
lemma v_sq{A:ℝ}(hA:0<A):vectorScale A^2=1/(2*A):=sq_sqrt (by positivity)
lemma t_sq{A:ℝ}(hA:0<A):tensorScale A^2=2/A:=sq_sqrt (by positivity)

def S222(A:ℝ):ℝ:=2*A*scalarScale A^3
def S2pp(A p:ℝ):ℝ:=A*p*(p-1)*scalarScale A^3
def V22(A:ℝ):ℝ:=A*scalarScale A^2*vectorScale A
def Vpp(A p:ℝ):ℝ:=A*(p/2)*scalarScale A^2*vectorScale A
def V2p(A p:ℝ):ℝ:=A*sqrt (p*(p-1)/2)*scalarScale A^2*vectorScale A
def T(A:ℝ):ℝ:=A/4*scalarScale A^2*tensorScale A
def direct4(A:ℝ):ℝ:= -A*scalarScale A^4

theorem scalar_equal{A:ℝ}(hA:0<A)(p:ℝ):S222 A*S2pp A p=16*p*(p-1)/A:=by
 unfold S222 S2pp
 calc _=2*A^2*p*(p-1)*(scalarScale A^2)^3:=by ring
      _=_:=by rw [s_sq hA];field_simp [hA.ne'];ring
theorem scalar_crossed{A:ℝ}(hA:0<A)(p:ℝ):(S2pp A p)^2=8*p^2*(p-1)^2/A:=by
 unfold S2pp
 calc _=A^2*p^2*(p-1)^2*(scalarScale A^2)^3:=by ring
      _=_:=by rw [s_sq hA];field_simp [hA.ne'];ring
theorem vector_equal{A:ℝ}(hA:0<A)(p:ℝ):V22 A*Vpp A p=p/A:=by
 unfold V22 Vpp
 calc _=A^2*(p/2)*(scalarScale A^2)^2*vectorScale A^2:=by ring
      _=_:=by rw [s_sq hA,v_sq hA];field_simp [hA.ne']
theorem vector_crossed{A p:ℝ}(hA:0<A)(hp:2≤p):(V2p A p)^2=p*(p-1)/A:=by
 unfold V2p
 calc _=A^2*(sqrt (p*(p-1)/2))^2*(scalarScale A^2)^2*vectorScale A^2:=by ring
      _=_:=by
        rw [sq_sqrt (by apply div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)),s_sq hA,v_sq hA]
        field_simp [hA.ne']
theorem tensor_equal_crossed{A:ℝ}(hA:0<A):(T A)^2/2=1/(4*A):=by
 unfold T
 calc _=A^2/32*(scalarScale A^2)^2*tensorScale A^2:=by ring
      _=_:=by rw [s_sq hA,t_sq hA];field_simp [hA.ne'];ring
theorem quartic_direct{A:ℝ}(hA:0<A):direct4 A=(-4)/A:=by
 unfold direct4
 rw [show scalarScale A^4=(scalarScale A^2)^2 by ring,s_sq hA]
 field_simp [hA.ne'] <;>norm_num
#print axioms scalar_equal
#print axioms scalar_crossed
#print axioms vector_equal
#print axioms vector_crossed
#print axioms tensor_equal_crossed
#print axioms quartic_direct
end AdS5CFT4.Protected.MixedQuartic.RelativeAction
