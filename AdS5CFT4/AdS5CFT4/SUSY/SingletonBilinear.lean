import AdS5CFT4.SUSY.SingletonSuperOscillator
import Mathlib.Tactic.NoncommRing

/-! Graded oscillator bilinear closure. Prove the required four-
operator cancellation in a general associative ring and apply
it to the actual infinite Bargmann/exterior endomorphisms. The
matrices are not substituted for these true operators. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton

def xor (a b:Bool):Bool:=a != b
def sgn (p q:Bool):ℤ:=if p&&q then -1 else 1

lemma signed_eq_zsmul{A:Type*}[AddGroup A](p q:Bool)(a:A):
 signed p q a=sgn p q • a:=by
 cases p <;>cases q <;>simp [signed,Canonical.signed,sgn]

lemma signs(p q r s:Bool):
 sgn q r*sgn p r=sgn (xor p q) (xor r s)*(sgn s p*sgn s q):=by
 cases p <;>cases q <;>cases r <;>cases s <;>decide

def E(i j:SI):Op:=U i*V j

private theorem bilinear_ring {A:Type*}[Ring A]
 (p q r s:Bool)(d e:Bool)(u v x y:A)
 (hVX:v*x=signed q r (x*v)+(if d then 1 else 0))
 (hYU:y*u=signed s p (u*y)+(if e then 1 else 0))
 (hUX:u*x=signed p r (x*u))
 (hYV:y*v=signed s q (v*y)):
 (u*v)*(x*y)-signed (xor p q) (xor r s) ((x*y)*(u*v))=
 (if d then u*y else 0)-signed (xor p q) (xor r s) (if e then x*v else 0):=by
 simp only [signed_eq_zsmul] at hVX hYU hUX hYV ⊢
 have F:(u*v)*(x*y)=(sgn q r*sgn p r) • ((x*u)*(v*y))+
      (if d then u*y else 0):=by
  calc
   _=u*(v*x)*y:=by noncomm_ring
   _=u*(sgn q r • (x*v)+(if d then 1 else 0))*y:=by rw [hVX]
   _=sgn q r • ((u*x)*(v*y))+(if d then u*y else 0):=by
     cases d <;>cases q <;>cases r <;>simp [sgn,mul_add,add_mul,mul_assoc]
   _=_:=by rw [hUX,smul_mul_assoc,smul_smul]
 have G:(x*y)*(u*v)=(sgn s p*sgn s q) • ((x*u)*(v*y))+
      (if e then x*v else 0):=by
  calc
   _=x*(y*u)*v:=by noncomm_ring
   _=x*(sgn s p • (u*y)+(if e then 1 else 0))*v:=by rw [hYU]
   _=sgn s p • ((x*u)*(y*v))+(if e then x*v else 0):=by
     cases e <;>cases s <;>cases p <;>simp [sgn,mul_add,add_mul,mul_assoc]
   _=_:=by rw [hYV,mul_smul_comm,smul_smul]
 rw [F,G,smul_add,smul_smul,←signs]
 abel

theorem gl_bracket(i j k l:SI):
 E i j*E k l-signed (xor (odd i) (odd j)) (xor (odd k) (odd l)) (E k l*E i j)=
 (if j=k then E i l else 0)-
    signed (xor (odd i) (odd j)) (xor (odd k) (odd l)) (if l=i then E k j else 0):=by
 classical
 have H:=bilinear_ring (A:=Op) (odd i) (odd j) (odd k) (odd l)
  (decide (j=k)) (decide (l=i)) (U i) (V j) (U k) (V l)
  (by simpa [δ,Canonical.CanonicalData.delta] using vu_swap j k)
  (by simpa [δ,Canonical.CanonicalData.delta] using vu_swap l i)
  (u_swap i k) (v_swap l j)
 simpa [E] using H

#print axioms gl_bracket
end AdS5CFT4.SUSY.Singleton
