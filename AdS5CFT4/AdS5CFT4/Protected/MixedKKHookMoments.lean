import AdS5CFT4.Protected.MixedKKVectorAngular
/-! Distinct from a scalar Fischer projector: the ambient transverse hook
inner product requires the bilinear first derivative on *both* polarized
sphere harmonics, including the coincident pair of marked indices. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.VectorVertex
open RoundFive
private lemma affine (a b:ℂ):HasDerivAt (fun t:ℂ=>a+t*b) b 0:=by
 simpa using (((hasDerivAt_id' (0:ℂ)).mul_const b).const_add a)
lemma base (k:ℕ)(y a:Six)(hy:scalar y y=0)(ha:scalar a a=0):
 integ (Y y^k*Y a^k)=(sphereTwo k:ℂ)*scalar y a^k:=by
 exact two_null y a hy ha k
theorem one_right(n:ℕ)(y a b:Six)(hy:scalar y y=0)(ha:scalar a a=0)(hb:scalar b b=0)
 (ab:scalar a b=0):integ (Y y^(n+1)*(Y a^n*Y b))=
 (sphereTwo (n+1):ℂ)*scalar y a^n*scalar y b:=by
 have e(t:ℂ):integ (Y y^(n+1)*(Y a+t • Y b)^(n+1))=
   (sphereTwo (n+1):ℂ)*(scalar y a+t*scalar y b)^(n+1):=by
  rw [←Y_add,base _ _ _ hy (null_line ha hb ab t),scalar_symm y _,dot_add,scalar_symm a y,scalar_symm b y]
 have H:=int_d (Y y^(n+1)) (Y a) (Y b) n
 rw [funext e] at H
 have h:=H.unique (((affine (scalar y a) (scalar y b)).pow (n+1)).const_mul (sphereTwo (n+1):ℂ))
 simp only [zero_mul,add_zero,Nat.cast_add,Nat.cast_one,Nat.add_one_sub_one] at h
 have nz:(n:ℂ)+1≠0:=by exact_mod_cast (show n+1≠0 by omega)
 apply mul_left_cancel₀ nz;linear_combination h
theorem two_mark(n:ℕ)(y z a b:Six)(hy:scalar y y=0)(hz:scalar z z=0)(yz:scalar y z=0)
 (ha:scalar a a=0)(hb:scalar b b=0)(ab:scalar a b=0):
 ((n:ℂ)+1)*integ ((Y a^n*Y b)*(Y y^n*Y z))=
 (sphereTwo (n+1):ℂ)*((n:ℂ)*scalar y a^(n-1)*scalar z a*scalar y b+scalar y a^n*scalar z b):=by
 have e(t:ℂ):integ ((Y a^n*Y b)*(Y y+t • Y z)^(n+1))=
 (sphereTwo (n+1):ℂ)*(scalar y a+t*scalar z a)^n*(scalar y b+t*scalar z b):=by
  rw [←Y_add,mul_comm,one_right _ _ _ _ (null_line hy hz yz t) ha hb ab,dot_add,dot_add]
 have H:=int_d (Y a^n*Y b) (Y y) (Y z) n
 rw [funext e] at H
 have D:=(((affine (scalar y a) (scalar z a)).pow n).const_mul (sphereTwo (n+1):ℂ)).mul
   (affine (scalar y b) (scalar z b))
 have h:=H.unique D
 simp only [Pi.pow_apply,zero_mul,add_zero] at h
 linear_combination h
end AdS5CFT4.Protected.MixedExchange.VectorVertex
#print axioms AdS5CFT4.Protected.MixedExchange.VectorVertex.two_mark
