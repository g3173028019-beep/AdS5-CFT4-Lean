import AdS5CFT4.SUSY.FullMixedFlavorSuper
/-! Literal global homogeneous linear supercharge acting
on creation coordinates and dual contraction coordinates.
The graded two-letter coproduct is derived from the actual
whole-Fock generator, including finite-color CAR signs. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open BigOperators
open SL2Finite (Ix)
def flavorSign{K L:ℕ}(a b c:Label K L):ℂ:=koszul a c*koszul b c
lemma flavorSign_swap{K L:ℕ}(a b c:Label K L):flavorSign a b c=flavorSign b a c:=by unfold flavorSign;ring
lemma flavorSign_real{K L:ℕ}(a b c:Label K L):star (flavorSign a b c)=flavorSign a b c:=by simp [flavorSign,star_mul,k_real,mul_comm]
lemma flavorSign_square{K L:ℕ}(a b c:Label K L):flavorSign a b c*flavorSign a b c=1:=by
 unfold flavorSign
 calc
  _=(koszul a c*koszul a c)*(koszul b c*koszul b c):=by ring
  _=_:=by rw [k_square,k_square,one_mul]
theorem global_create{K L N:ℕ}(a b c:Label K L)(r:Ix N):
 flavorE a b*create (c,r)-flavorSign a b c • (create (c,r)*flavorE a b)=
  if b=c then create (a,r) else 0:=by
 apply LinearMap.ext;intro w
 unfold flavorE
 simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.mul_apply,LinearMap.sum_apply,map_sum,
  Finset.smul_sum,←Finset.sum_sub_distrib]
 have E(s:Ix N):bilinear (a,s) (b,s) (create (c,r) w)-
   flavorSign a b c • create (c,r) (bilinear (a,s) (b,s) w)=
    δ (b,s) (c,r) • create (a,s) w:=
  LinearMap.congr_fun (bilinear_create (a,s) (b,s) (c,r)) w
 simp_rw [E]
 by_cases B:b=c <;>simp [δ,Prod.mk.injEq,B,ite_smul,apply_ite,Finset.sum_ite_eq']
theorem global_remove{K L N:ℕ}(a b c:Label K L)(r:Ix N):
 flavorE a b*remove (c,r)-flavorSign a b c • (remove (c,r)*flavorE a b)=
  -(flavorSign a b c) • (if a=c then remove (b,r) else 0):=by
 have E:=Adj_sub (Adj_mul (actual_flavor_adjoint (N:=N) b a) (mode_adjoint (c,r)))
   (Adj_smul (Adj_mul (mode_adjoint (c,r)) (actual_flavor_adjoint (N:=N) b a)) (flavorSign b a c))
 have F:=Adj_ite (mode_adjoint (b,r)) (a=c)
 rw [←global_create b a c r] at F
 have T:=Adj_unique E F
 rw [flavorSign_real,flavorSign_swap b a c] at T
 apply LinearMap.ext;intro w
 have J:=LinearMap.congr_fun T w
 change remove (c,r) (flavorE a b w)-flavorSign a b c • flavorE a b (remove (c,r) w)=
  (if a=c then remove (b,r) else 0) w at J
 change flavorE a b (remove (c,r) w)-flavorSign a b c • remove (c,r) (flavorE a b w)=
  -(flavorSign a b c) • (if a=c then remove (b,r) else 0) w
 rw [←J,neg_smul,smul_sub,smul_smul,flavorSign_square,one_smul]
 abel
theorem pair_global_create{K L N:ℕ}(a b c d:Label K L)(r s:Ix N):
 flavorE a b*(create (c,r)*create (d,s))-
 (flavorSign a b c*flavorSign a b d) • ((create (c,r)*create (d,s))*flavorE a b)=
 (if b=c then create (a,r) else 0)*create (d,s)+
 flavorSign a b c • (create (c,r)*(if b=d then create (a,s) else 0)):=by
 apply LinearMap.ext;intro w
 have C:=LinearMap.congr_fun (global_create a b c r) (create (d,s) w)
 have D:=LinearMap.congr_fun (global_create a b d s) w
 change flavorE a b (create (c,r) (create (d,s) w))-
  flavorSign a b c • create (c,r) (flavorE a b (create (d,s) w))=
  (if b=c then create (a,r) else 0) (create (d,s) w) at C
 change flavorE a b (create (d,s) w)-flavorSign a b d • create (d,s) (flavorE a b w)=
  (if b=d then create (a,s) else 0) w at D
 change flavorE a b (create (c,r) (create (d,s) w))-
  (flavorSign a b c*flavorSign a b d) • create (c,r) (create (d,s) (flavorE a b w))=
  (if b=c then create (a,r) else 0) (create (d,s) w)+
  flavorSign a b c • create (c,r) ((if b=d then create (a,s) else 0) w)
 rw [←C,←D,map_sub,map_smul,smul_sub,smul_smul]
 abel
#print axioms global_create
#print axioms global_remove
#print axioms pair_global_create
end AdS5CFT4.SUSY.FullMixed
