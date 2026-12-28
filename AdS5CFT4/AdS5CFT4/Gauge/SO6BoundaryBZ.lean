import AdS5CFT4.Gauge.SO6BoundaryForms4
/-! Canonical non-Abelian Bardeen--Zumino polynomial from the
original chiral connection on an actual four-coordinate
boundary. Exterior derivatives use the literal ordinary
coordinate jets and independently proved non-Abelian Bianchi.
The BZ 3-form bridges the canonical consistent anomaly and
covariant F² without assuming graded exterior calculus. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6CS.Boundary4
open AdS5CFT4.Gauge.SO6CS Matrix

theorem exterior3_add(D E:Ix→Three)(i j k l:Ix):
    exterior3 (D+E) i j k l=exterior3 D i j k l+exterior3 E i j k l:=by
  unfold exterior3
  simp only [Pi.add_apply]
  abel
theorem exterior3_sub(D E:Ix→Three)(i j k l:Ix):
    exterior3 (D-E) i j k l=exterior3 D i j k l-exterior3 E i j k l:=by
  unfold exterior3
  simp only [Pi.sub_apply]
  abel
theorem exterior3_scale(c:ℂ)(D:Ix→Three)(i j k l:Ix):
    exterior3 (c•D) i j k l=c•exterior3 D i j k l:=by
  unfold exterior3
  simp only [Pi.smul_apply,smul_add,smul_sub]
theorem exterior_zero2(A:One)(i j k l:Ix):w13 A (0:Three) i j k l=0:=by simp [w13]
theorem w13_add(A:One)(C D:Three)(i j k l:Ix):
    w13 A (C+D) i j k l=w13 A C i j k l+w13 A D i j k l:=by
  unfold w13
  simp only [Pi.add_apply,mul_add]
  abel
theorem w13_sub(A:One)(C D:Three)(i j k l:Ix):
    w13 A (C-D) i j k l=w13 A C i j k l-w13 A D i j k l:=by
  unfold w13
  simp only [Pi.sub_apply,mul_sub]
  abel
theorem w13_scale(c:ℂ)(A:One)(C:Three)(i j k l:Ix):
    w13 A (c•C) i j k l=c•w13 A C i j k l:=by
  unfold w13
  simp only [Pi.smul_apply,Matrix.mul_smul,smul_add,smul_sub]
theorem w31_add(C D:Three)(A:One)(i j k l:Ix):
    w31 (C+D) A i j k l=w31 C A i j k l+w31 D A i j k l:=by
  unfold w31
  simp only [Pi.add_apply,add_mul]
  abel
theorem w31_sub(C D:Three)(A:One)(i j k l:Ix):
    w31 (C-D) A i j k l=w31 C A i j k l-w31 D A i j k l:=by
  unfold w31
  simp only [Pi.sub_apply,sub_mul]
  abel
theorem w31_scale(c:ℂ)(C:Three)(A:One)(i j k l:Ix):
    w31 (c•C) A i j k l=c•w31 C A i j k l:=by
  unfold w31
  simp only [Pi.smul_apply,Matrix.smul_mul,smul_add,smul_sub]
theorem w22_add_left(P Q R:Two)(i j k l:Ix):
    w22 (P+Q) R i j k l=w22 P R i j k l+w22 Q R i j k l:=by
  unfold w22
  simp only [Pi.add_apply,add_mul]
  abel
theorem w22_add_right(P Q R:Two)(i j k l:Ix):
    w22 P (Q+R) i j k l=w22 P Q i j k l+w22 P R i j k l:=by
  unfold w22
  simp only [Pi.add_apply,mul_add]
  abel

def a3Jet(A:One)(P:Two):Ix→Three:=jet12 A (a2 A) P (jet11 A A P P)
def mid(A:One)(B:Two):Four:=w13 A (w21 B A)

theorem actual_exterior_cube(A:One)(P:Two)(i j k l:Ix):
    exterior3 (a3Jet A P) i j k l=
      w22 (da P) (a2 A) i j k l-mid A (da P) i j k l+w22 (a2 A) (da P) i j k l:=by
  have E:exterior2 (jet11 A A P P)=w21 (da P) A-w12 A (da P):=by
    funext a b c
    exact exterior_leibniz11 A A P P a b c
  unfold a3Jet mid
  rw [exterior_leibniz12,E,w13_sub,assoc_112]
  abel

def canonical3(A:One)(P:Two):Three:=w12 A (da P)+(1/2:ℂ)•a3 A
def canonical3Jet(A:One)(P:Two)(Q:Three):Ix→Three:=
    jet12 A (da P) P (dda Q)+(1/2:ℂ)•a3Jet A P
def canonical4(A:One)(P:Two)(Q:Three):Four:=exterior3 (canonical3Jet A P Q)
def bz3(A:One)(P:Two):Three:=
    w12 A (F A P)+w21 (F A P) A-(1/2:ℂ)•a3 A
def bz3Jet(A:One)(P:Two)(Q:Three):Ix→Three:=
    jet12 A (F A P) P (dF A P Q)+jet21 (F A P) A (dF A P Q) P-(1/2:ℂ)•a3Jet A P

def covariant3(A:One)(C:Three)(R:Ix→Three):Four:=fun i j k l=>
    exterior3 R i j k l+
      comm (A i) (C j k l)-comm (A j) (C i k l)+comm (A k) (C i j l)-comm (A l) (C i j k)

theorem actual_covariant_boundary3(A:One)(C:Three)(R:Ix→Three)(i j k l:Ix):
    covariant3 A C R i j k l=exterior3 R i j k l+w13 A C i j k l+w31 C A i j k l:=by
  unfold covariant3 w13 w31 comm
  noncomm_ring

theorem actual_canonical_exterior(A:One)(P:Two)(Q:Three)(sym:∀i j k,Q i j k=Q j i k)(i j k l:Ix):
    canonical4 A P Q i j k l=w22 (da P) (da P) i j k l+
      (1/2:ℂ)•(w22 (da P) (a2 A) i j k l-mid A (da P) i j k l+w22 (a2 A) (da P) i j k l):=by
  have E:exterior2 (dda Q)=0:=by
    funext a b c
    exact exterior_da_zero Q sym a b c
  unfold canonical4 canonical3Jet
  rw [exterior3_add,exterior3_scale,exterior_leibniz12,E,exterior_zero2,sub_zero,
    actual_exterior_cube]

theorem actual_BZ_exterior(A:One)(P:Two)(Q:Three)(sym:∀i j k,Q i j k=Q j i k)(i j k l:Ix):
    covariant3 A (bz3 A P) (bz3Jet A P Q) i j k l=
      w22 (da P) (F A P) i j k l+w22 (F A P) (da P) i j k l+
      (2:ℂ)•w22 (a2 A) (F A P) i j k l+(2:ℂ)•w22 (F A P) (a2 A) i j k l-
      (1/2:ℂ)•(w22 (da P) (a2 A) i j k l-mid A (da P) i j k l+w22 (a2 A) (da P) i j k l)-
      w22 (a2 A) (a2 A) i j k l:=by
  have D:exterior2 (dF A P Q)=w21 (F A P) A-w12 A (F A P):=by
    funext a b c
    exact ordinary_curvature_bianchi A P Q sym a b c
  have C:a3 A=w21 (a2 A) A:=by
    funext a b c
    exact (assoc_cube A a b c).symm
  rw [actual_covariant_boundary3]
  unfold bz3 bz3Jet
  rw [exterior3_sub,exterior3_add,exterior3_scale,exterior_leibniz12,exterior_leibniz21,
    D,w13_sub,w31_sub,assoc_112,assoc_211,actual_exterior_cube,
    w13_sub,w13_add,w13_scale,w31_sub,w31_add,w31_scale,assoc_112,assoc_211]
  have J:w13 A (w21 (F A P) A) i j k l=w31 (w12 A (F A P)) A i j k l:=assoc_121 _ _ _ _ _ _ _
  have O:w13 A (a3 A) i j k l=w22 (a2 A) (a2 A) i j k l:=assoc_112 _ _ _ _ _ _ _
  have K:w31 (a3 A) A i j k l=w22 (a2 A) (a2 A) i j k l:=by
    rw [C,assoc_211]
    rfl
  simp only [J,O,K,assoc_112,assoc_211]
  unfold a2
  module

theorem actual_Bardeen_Zumino(A:One)(P:Two)(Q:Three)(sym:∀i j k,Q i j k=Q j i k)(i j k l:Ix):
    covariant3 A (bz3 A P) (bz3Jet A P Q) i j k l=
      (3:ℂ)•w22 (F A P) (F A P) i j k l-canonical4 A P Q i j k l:=by
  rw [actual_BZ_exterior A P Q sym,actual_canonical_exterior A P Q sym]
  have E:F A P=da P+a2 A:=by funext a b;exact curvature_wedge A P a b
  rw [E]
  simp only [w22_add_left,w22_add_right,smul_add,smul_sub]
  module
#print axioms actual_canonical_exterior
#print axioms actual_BZ_exterior
#print axioms actual_Bardeen_Zumino
end AdS5CFT4.Gauge.SO6CS.Boundary4
