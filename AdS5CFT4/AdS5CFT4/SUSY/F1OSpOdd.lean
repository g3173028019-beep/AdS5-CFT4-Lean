import AdS5CFT4.SUSY.F1OSpQuaternion
/-! The physical straight F1 κ-fixed carrier is exactly the
space of intertwiners of the two quaternionic involutions:
J_A conjugate(B)=B J_S. Use the real-linear equivalence to
the already counted true positive-chiral F1 seeds. -/
noncomputable section
open Matrix BigOperators
open scoped Kronecker
namespace AdS5CFT4.SUSY.IIBSpin.F1OSp
open SchurKK

def pack(B:M):V16:=fun p=>B p.2 p.1
def read(v:V16):M:=fun i j=>v (j,i)
@[simp] lemma pack_read(v:V16):pack (read v)=v:=by ext ⟨j,i⟩;rfl
@[simp] lemma read_pack(B:M):read (pack B)=B:=rfl
lemma read_inj:Function.Injective read:=by
 intro v w h
 have E:=congrArg pack h
 simpa using E
lemma read_action(v:V16):
 read (f1Q v)=JA*mbar (read v)*JSᵀ:=by
 rw [f1_quaternion]
 ext i j
 simp only [read,Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.kronecker_apply,
  Fintype.sum_prod_type,mbar,Matrix.map_apply,conjV,Matrix.transpose_apply,Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro a ha
 apply Finset.sum_congr rfl
 intro b hb
 change JS j a * JA i b * star (v (a,b))=JA i b * star (v (a,b))*JS j a
 ring

lemma mbar_add_F1(A B:M):mbar (A+B)=mbar A+mbar B:=by ext i j;simp [mbar]

def oddCond(B:M):Prop:=JA*mbar B=B*JS
lemma read_fixed(v:V16):f1Q v=v↔oddCond (read v):=by
 rw [←read_inj.eq_iff,read_action,JS_skew]
 unfold oddCond
 constructor
 · intro E
   have F:=congrArg (fun A:M=>A*JS) E
   rw [mul_assoc,neg_mul,JS_sq,neg_neg,mul_one] at F
   exact F
 · intro E
   rw [E,mul_assoc,mul_neg,JS_sq,neg_neg,mul_one]

def oddCarrier:Submodule ℝ M where
 carrier:={B|oddCond B}
 zero_mem':=by simp [oddCond,mbar_zero]
 add_mem':=by
  intro B C hB hC
  change oddCond (B+C)
  unfold oddCond at *
  rw [mbar_add_F1,Matrix.mul_add,Matrix.add_mul,hB,hC]
 smul_mem':=by
  intro r B h
  change oddCond ((r:ℂ) • B)
  unfold oddCond at *
  rw [mbar_smul,show star (r:ℂ)=(r:ℂ) by simp,Matrix.mul_smul,Matrix.smul_mul,h]

def oddSeedEquiv:oddCarrier≃ₗ[ℝ]f1Fixed where
 toFun B:=⟨pack B.val,by
   change f1Q (pack B.val)=pack B.val
   rw [read_fixed,read_pack]
   exact B.property⟩
 invFun v:=⟨read v.val,(read_fixed _).mp v.property⟩
 left_inv:=by intro B;apply Subtype.ext;exact read_pack B.val
 right_inv:=by intro v;apply Subtype.ext;exact pack_read v.val
 map_add':=by intro B C;apply Subtype.ext;rfl
 map_smul':=by intro r B;apply Subtype.ext;rfl

theorem true_odd_dim:Module.finrank ℝ oddCarrier=16:=by
 rw [LinearEquiv.finrank_eq oddSeedEquiv,F1_fixed_dim]
theorem exact_physical_odd(B:M):oddCond B↔pack B∈f1Fixed:=by
 change oddCond B↔f1Q (pack B)=pack B
 rw [read_fixed,read_pack]

#print axioms read_action
#print axioms read_fixed
#print axioms exact_physical_odd
#print axioms true_odd_dim
end AdS5CFT4.SUSY.IIBSpin.F1OSp
