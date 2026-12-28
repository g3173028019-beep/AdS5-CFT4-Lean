import AdS5CFT4.SUSY.FullMixedGauge
/-! True all-letter finite-color graded bilinears. The mixed
bosonic/fermionic CCR/CAR imply the literal gl(K|L) brackets
on every finite polynomial state, with no assumption of a
formal supermatrix acting on unspecified trace multiplets. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open BigOperators
set_option maxHeartbeats 400000
lemma k_sym{K L:ℕ}(a b:Label K L):koszul a b=koszul b a:=by
 cases a <;>cases b <;>rfl
lemma k_real{K L:ℕ}(a b:Label K L):star (koszul a b)=koszul a b:=by
 cases a <;>cases b <;>simp [koszul,odd]
theorem annihilation_exchange{K L N:ℕ}(p q:MMode K L N):
 remove p*remove q=koszul p.1 q.1 • (remove q*remove p):=by
 have E:=Adj_mul (mode_adjoint q) (mode_adjoint p)
 have F:=Adj_smul (Adj_mul (mode_adjoint p) (mode_adjoint q)) (koszul q.1 p.1)
 rw [←creation_exchange q p] at F
 have J:=Adj_unique E F
 rwa [k_real,k_sym q.1 p.1] at J
def bilinear{K L N:ℕ}(p q:MMode K L N):Op K L N:=create p*remove q
def braid{K L:ℕ}(a b c d:Label K L):ℂ:=koszul a c*koszul a d*koszul b c*koszul b d
lemma braid_real{K L:ℕ}(a b c d:Label K L):star (braid a b c d)=braid a b c d:=by
 simp [braid,star_mul,k_real,mul_comm,mul_left_comm]
lemma braid_cancel{K L:ℕ}(a b c d:Label K L):
 braid a b c d*koszul d a*koszul c a*koszul d b=koszul b c:=by
 unfold braid
 rw [k_sym d a,k_sym c a,k_sym d b]
 calc
  _=(koszul a c*koszul a c)*(koszul a d*koszul a d)*(koszul b d*koszul b d)*koszul b c:=by ring
  _=_:=by simp [k_square]
theorem bilinear_create{K L N:ℕ}(p q r:MMode K L N):
 bilinear p q*create r-(koszul p.1 r.1*koszul q.1 r.1) • (create r*bilinear p q)=δ q r • create p:=by
 apply LinearMap.ext;intro w
 have E:=LinearMap.congr_fun (mode_CAR q r) w
 change remove q (create r w)=δ q r • w+koszul q.1 r.1 • create r (remove q w) at E
 have F:=LinearMap.congr_fun (creation_exchange p r) (remove q w)
 change create p (create r (remove q w))=koszul p.1 r.1 • create r (create p (remove q w)) at F
 change create p (remove q (create r w))-
   (koszul p.1 r.1*koszul q.1 r.1) • create r (create p (remove q w))=
   δ q r • create p w
 rw [E,map_add,map_smul,map_smul,F,smul_smul,mul_comm (koszul q.1 r.1)]
 abel
lemma normal_product{K L N:ℕ}(p q r s:MMode K L N):
 bilinear p q*bilinear r s=δ q r • bilinear p s+
   koszul q.1 r.1 • (create p*create r*remove q*remove s):=by
 apply LinearMap.ext;intro w
 have E:=LinearMap.congr_fun (mode_CAR q r) (remove s w)
 change remove q (create r (remove s w))=δ q r • remove s w+
  koszul q.1 r.1 • create r (remove q (remove s w)) at E
 change create p (remove q (create r (remove s w)))=
  δ q r • create p (remove s w)+koszul q.1 r.1 • create p (create r (remove q (remove s w)))
 rw [E,map_add,map_smul,map_smul]
theorem actual_superbracket{K L N:ℕ}(p q r s:MMode K L N):
 bilinear p q*bilinear r s-braid p.1 q.1 r.1 s.1 • (bilinear r s*bilinear p q)=
 δ q r • bilinear p s-(braid p.1 q.1 r.1 s.1*δ s p) • bilinear r q:=by
 rw [normal_product,normal_product r s p q,smul_add,smul_smul,smul_smul]
 have E:create r*create p*remove s*remove q=
  (koszul r.1 p.1*koszul s.1 q.1) • (create p*create r*remove q*remove s):=by
  apply LinearMap.ext;intro w
  have C:=LinearMap.congr_fun (creation_exchange r p) (remove s (remove q w))
  have A:=LinearMap.congr_fun (annihilation_exchange s q) w
  change create r (create p (remove s (remove q w)))=
    koszul r.1 p.1 • create p (create r (remove s (remove q w))) at C
  change remove s (remove q w)=koszul s.1 q.1 • remove q (remove s w) at A
  change create r (create p (remove s (remove q w)))=
    (koszul r.1 p.1*koszul s.1 q.1) • create p (create r (remove q (remove s w)))
  rw [C,A,map_smul,map_smul,smul_smul]
 rw [E,smul_smul]
 have S:braid p.1 q.1 r.1 s.1*koszul s.1 p.1*(koszul r.1 p.1*koszul s.1 q.1)=koszul q.1 r.1:=by
  rw [←mul_assoc,braid_cancel]
 rw [S]
 abel
#print axioms annihilation_exchange
#print axioms bilinear_create
#print axioms actual_superbracket
end AdS5CFT4.SUSY.FullMixed
