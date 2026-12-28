import AdS5CFT4.Gauge.MarginalFGMetric
/-! Literal radial Christoffel rows and Ricci_{zz} of the
unit-AdS-radius FG metric z⁻²(dz²+g_ij(z,x)dx^idx^j).
All tangential first jets are arbitrary and no diagonal or
commuting radial matrix ansatz is used. The component Ricci
formula at the chart point is the genuine coordinate formula. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonlinearFG
open Real Matrix Finset
open AdS5CFT4.Gauge.GravitonCubic (I M)
open scoped BigOperators
abbrev Ix:=Option I
def isum(f:Ix→ℝ):ℝ:=f none+∑i:I,f (some i)
def invBulk(z:ℝ)(A:M):Ix→Ix→ℝ
 | none,none=>z^2
 | some i,some j=>z^2*A i j
 | _,_=>0
def radialBulk(z:ℝ)(G D:M):Ix→Ix→ℝ
 | none,none=> -2/z^3
 | some i,some j=>D i j/z^2-2*G i j/z^3
 | _,_=>0
def metricPartial(z:ℝ)(G D:M)(DX:I→M):Ix→Ix→Ix→ℝ
 | none,i,j=>radialBulk z G D i j
 | some k,some i,some j=>DX k i j/z^2
 | _,_,_=>0
def gamma(z:ℝ)(G A D:M)(DX:I→M)(k i j:Ix):ℝ:=
  isum (fun p=>invBulk z A k p/2*(metricPartial z G D DX i p j+
    metricPartial z G D DX j p i-metricPartial z G D DX p i j))
def Bz(z:ℝ)(A D:M):M:=(1/2:ℝ)•(A*D)-(1/z)•1
theorem actual_Grr(z:ℝ)(zp:0<z)(G A D:M)(DX:I→M):
    gamma z G A D DX none none none= -1/z∧
    (∀i:I,gamma z G A D DX (some i) none none=0)∧
    (∀i:I,gamma z G A D DX none none (some i)=0):=by
  constructor
  · simp [gamma,isum,invBulk,metricPartial,radialBulk];field_simp [zp.ne'] <;>ring
  constructor <;>intro i <;>simp [gamma,isum,invBulk,metricPartial,radialBulk]
theorem actual_radial_gamma {z:ℝ}(zp:0<z)(G A D:M)(DX:I→M)
    (E:A*G=1)(i j:I):gamma z G A D DX (some i) none (some j)=Bz z A D i j:=by
  unfold gamma isum invBulk metricPartial radialBulk Bz
  simp only [zero_mul,zero_add,add_zero,sub_zero,Matrix.mul_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul]
  have H:(∑p:I,z^2*A i p/2*(D p j/z^2-2*G p j/z^3))=
      1/2*(∑p:I,A i p*D p j)-1/z*(∑p:I,A i p*G p j):=by
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl;intro p _
    field_simp [zp.ne'] <;>ring
  rw [H]
  change _=_
  rw [show (∑p:I,A i p*G p j)=(1:M) i j by rw [←Matrix.mul_apply,E]]
  ring
theorem gamma_lower_symmetric(z:ℝ)(G A D:M)(DX:I→M)(k i j:Ix)
    (sym:∀a b,G a b=G b a)(symD:∀a b,D a b=D b a)(symDX:∀p a b,DX p a b=DX p b a):
    gamma z G A D DX k i j=gamma z G A D DX k j i:=by
  have H(p:Ix):metricPartial z G D DX p i j=metricPartial z G D DX p j i:=by
    cases p <;>cases i <;>cases j <;>simp [metricPartial,radialBulk,sym,symD,symDX]
  unfold gamma
  congr 1;funext p;rw [H p];ring
/-- In the radial coordinate formula spatial derivative of Γ^i_zz
is zero (its actual field is identically zero for every boundary
coordinate); radial derivative of Γ^z_zz cancels. The only
uncancelled derivative is ∂z trace Γ^i_zi. -/
def originalRicZZ(z:ℝ)(G A D:M)(DX:I→M)(Bder:M):ℝ:=
    (1/z^2)-(1/z^2+Bder.trace)+isum (fun a=>isum (fun b=>
      gamma z G A D DX a none none*gamma z G A D DX b a b-
      gamma z G A D DX a none b*gamma z G A D DX b none a))
theorem actual_original_RicZZ {z:ℝ}(zp:0<z)(G A D:M)(DX:I→M)(Bd:M)
    (E:A*G=1)(sym:∀a b,G a b=G b a)(symD:∀a b,D a b=D b a)(symDX:∀p a b,DX p a b=DX p b a):
    originalRicZZ z G A D DX Bd=
      -Bd.trace-(1/z)*(Bz z A D).trace-((Bz z A D)*(Bz z A D)).trace:=by
  obtain ⟨g0,g1,g2⟩:=actual_Grr z zp G A D DX
  have g3(i j:I):gamma z G A D DX (some i) none (some j)=Bz z A D i j:=
    actual_radial_gamma zp G A D DX E i j
  have g4(i j:I):gamma z G A D DX (some i) (some j) none=Bz z A D i j:=by
    rw [gamma_lower_symmetric z G A D DX _ _ _ sym symD symDX,g3]
  let C:M:=Bz z A D
  change originalRicZZ z G A D DX Bd= -Bd.trace-(1/z)*C.trace-(C*C).trace
  have g3c(i j:I):gamma z G A D DX (some i) none (some j)=C i j:=g3 i j
  have g4c(i j:I):gamma z G A D DX (some i) (some j) none=C i j:=g4 i j
  have H0:isum (fun b=>gamma z G A D DX none none none*gamma z G A D DX b none b-
      gamma z G A D DX none none b*gamma z G A D DX b none none)=-(1/z)*C.trace:=by
    unfold isum
    simp_rw [g0,g1,g2,g3c]
    simp [Matrix.trace,Matrix.diag,Finset.mul_sum,Finset.sum_neg_distrib]
    simp only [Fin.sum_univ_four]
    ring
  have H1(i:I):isum (fun b=>gamma z G A D DX (some i) none none*gamma z G A D DX b (some i) b-
      gamma z G A D DX (some i) none b*gamma z G A D DX b none (some i))= -(∑j:I,C i j*C j i):=by
    unfold isum
    simp_rw [g1,g2,g3c]
    simp [Finset.sum_neg_distrib]
  unfold originalRicZZ
  rw [isum,H0]
  simp_rw [H1,Finset.sum_neg_distrib]
  change _= -Bd.trace-(1/z)*C.trace-(∑i:I,(∑j:I,C i j*C j i))
  ring
#print axioms actual_Grr
#print axioms actual_radial_gamma
#print axioms actual_original_RicZZ
end AdS5CFT4.Gauge.NonlinearFG
