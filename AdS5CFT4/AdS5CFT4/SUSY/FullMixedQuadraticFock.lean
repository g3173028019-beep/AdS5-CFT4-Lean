import AdS5CFT4.SUSY.FullMixedDensityIntertwiner
/-! Actual quadratic gauge-invariant states use the true
mixed polynomial-exterior Fock vacuum. Both annihilators
are literal operators. Their two-letter read includes
the exact direct/exchange CAR sign on arbitrary labels. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open BigOperators
def vacuum(K L N:ℕ):Mix K L N:=Finsupp.single 0 1
lemma vacuum_nonzero(K L N:ℕ):vacuum K L N≠0:=by
 intro H
 have E:=congrArg (fun w:Mix K L N=>w 0) H
 simp [vacuum] at E
lemma remove_vac{K L N:ℕ}(p:MMode K L N):remove p (vacuum K L N)=0:=by
 rcases p with ⟨a,i,j⟩;cases a
 · simp [remove,vacuum,BA_single]
 · simp [remove,FA,vacuum,FAraw_single,DerivativeFermion.A_vac,LinearMap.smul_apply]
theorem read_one{K L N:ℕ}(p q:MMode K L N):
 remove p (create q (vacuum K L N))=δ p q • vacuum K L N:=by
 have E:=LinearMap.congr_fun (mode_CAR p q) (vacuum K L N)
 change remove p (create q (vacuum K L N))=δ p q • vacuum K L N+
    koszul p.1 q.1 • create q (remove p (vacuum K L N)) at E
 rwa [remove_vac,map_zero,smul_zero,add_zero] at E
theorem read_two{K L N:ℕ}(p q r s:MMode K L N):
 remove q (remove p (create r (create s (vacuum K L N))))=
 (δ p r*δ q s+koszul p.1 r.1*δ p s*δ q r) • vacuum K L N:=by
 have E:=LinearMap.congr_fun (mode_CAR p r) (create s (vacuum K L N))
 change remove p (create r (create s (vacuum K L N)))=
   δ p r • create s (vacuum K L N)+koszul p.1 r.1 • create r (remove p (create s (vacuum K L N))) at E
 rw [E,read_one,map_add,map_smul,map_smul,map_smul,map_smul,read_one,read_one]
 simp only [smul_smul]
 module
def ld{K L:ℕ}(a b:Label K L):ℂ:=if a=b then 1 else 0
def cd{N:ℕ}(a b:CPair N):ℂ:=if a=b then 1 else 0
lemma delta_split{K L N:ℕ}(a b:Label K L)(p q:SL2Finite.Ix N):
 δ (a,p) (b,q)=ld a b*(if p=q then 1 else 0):=by
 by_cases A:a=b <;>by_cases B:p=q <;>simp [δ,ld,A,B]
theorem read_pair{K L N:ℕ}(u v:Packet K L N):
 pairRemove u (pairCreate v (vacuum K L N))=
 (δ (first u) (first v)*δ (second u) (second v)+koszul u.1.1 v.1.1*δ (first u) (second v)*δ (second u) (first v)) • vacuum K L N:=
 read_two _ _ _ _
#print axioms vacuum_nonzero
#print axioms read_two
#print axioms read_pair
end AdS5CFT4.SUSY.FullMixed
