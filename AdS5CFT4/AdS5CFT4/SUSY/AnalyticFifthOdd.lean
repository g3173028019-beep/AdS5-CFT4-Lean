import AdS5CFT4.SUSY.AnalyticFifthResidual
import AdS5CFT4.SUSY.AnalyticWardPhase
/-! Enumerate exactly the two × (16+4) actual odd coordinates.
A linear residual λ⁽⁵⁾−T₅T₄⁻¹λ⁽¹..⁴⁾ is a genuine dual
linear form on the 40-component coordinate space. The four
coefficient vectors are measured using actual coordinate
basis evaluation. Its contraction with the real leading
fractional-action orbit is zero, not prescribed to vanish.
-/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.AnalyticWard.Five
open AnalyticWard
variable {R:Type*}[Field R][CharZero R]
abbrev Coord:=Bool × (Ix ⊕ Fin 4)
abbrev I5:=Fin (Fintype.card Coord)
def enum5:I5≃Coord:=(Fintype.equivFin Coord).symm
def code(b:Bool)(p:Ix⊕Fin 4):I5:=enum5.symm (b,p)
theorem number_odd:Fintype.card Coord=40:=by norm_num [Coord,Ix]
lemma code_inj(b c:Bool)(p q:Ix⊕Fin 4):
 code b p=code c q↔b=c∧p=q:=by simp [code]
def readBlock(b:Bool):OddVec R I5→ₗ[R]Block R where
 toFun v:=(fun i=>v (code b (.inl i)),fun i=>v (code b (.inr i)))
 map_add':=by intro a c;rfl
 map_smul':=by intro a c;rfl
def orbitAll(x y:Points R)(X Y:M2 R)(u:Params R×Params R):OddVec R I5:=
 fun i=>match enum5 i with
 | (false,.inl k)=>orbitLin x y u.1 k
 | (false,.inr k)=>fifthLin X Y u.1 k
 | (true,.inl k)=>orbitLin y x u.2 k
 | (true,.inr k)=>fifthLin Y X u.2 k
theorem read_orbit_lambda(x y:Points R)(X Y:M2 R)(u:Params R×Params R):
 readBlock false (orbitAll x y X Y u)=orbit5 x y X Y u.1:=by
 apply Prod.ext
 · funext i;change orbitAll x y X Y u (code false (.inl i))=_
   simp [orbitAll,code,orbit5]
 · funext i;change orbitAll x y X Y u (code false (.inr i))=_
   simp [orbitAll,code,orbit5]
theorem read_orbit_pi(x y:Points R)(X Y:M2 R)(u:Params R×Params R):
 readBlock true (orbitAll x y X Y u)=orbit5 y x Y X u.2:=by
 apply Prod.ext
 · funext i;change orbitAll x y X Y u (code true (.inl i))=_
   simp [orbitAll,code,orbit5]
 · funext i;change orbitAll x y X Y u (code true (.inr i))=_
   simp [orbitAll,code,orbit5]
def lamResidual(x y:Points R)(X Y:M2 R):OddVec R I5→ₗ[R]EndVec R:=
 (residual x y X Y).comp (readBlock false)
def lamForm(x y:Points R)(X Y:M2 R)(k:Fin 4):OddVec R I5:=
 fun i=>lamResidual x y X Y (Pi.single i 1) k
theorem dual_read(x y:Points R)(X Y:M2 R)(k:Fin 4)(v:OddVec R I5):
 (∑i:I5,v i*lamForm x y X Y k i)=lamResidual x y X Y v k:=by
 conv_rhs=>rw [←odd_vec_sum v,map_sum]
 simp [lamForm,Finset.sum_apply,map_smul,smul_eq_mul]
theorem true_annihilator(x y:Points R)(X Y:M2 R)(h:(orbitMatrix x y).det≠0)
 (u:Params R×Params R)(k:Fin 4):
 ∑i:I5,orbitAll x y X Y u i*lamForm x y X Y k i=0:=by
 rw [dual_read]
 change residual x y X Y (readBlock false (orbitAll x y X Y u)) k=0
 rw [read_orbit_lambda,actual_residual _ _ _ _ h]
 rfl
lemma read_fifth_basis(k:Fin 4):
 readBlock false (Pi.single (code false (.inr k)) (1:R))=(0,Pi.single k 1):=by
 apply Prod.ext
 · funext i;change (Pi.single (code false (.inr k)) (1:R):OddVec R I5) (code false (.inl i))=0
   simp [Pi.single_apply,code_inj]
 · funext i;change (Pi.single (code false (.inr k)) (1:R):OddVec R I5) (code false (.inr i))=((Pi.single k (1:R):EndVec R) i)
   simp [Pi.single_apply,code_inj]
def projectLast:OddVec R I5→ₗ[R]EndVec R where
 toFun v:=fun k=>v (code false (.inr k))
 map_add':=by intro a b;rfl
 map_smul':=by intro a b;rfl
theorem fifth_unit_read(x y:Points R)(X Y:M2 R)(k:Fin 4):
 projectLast (lamForm x y X Y k)=Pi.single k 1:=by
 funext i
 change lamResidual x y X Y (Pi.single (code false (.inr i)) 1) k=_
 rw [lamResidual,LinearMap.comp_apply,read_fifth_basis,residual_on_last]
 simp [Pi.single_apply,eq_comm]
lemma pi_basis_no_lambda(p:Ix⊕Fin 4):
 readBlock false (Pi.single (code true p) (1:R))=0:=by
 apply Prod.ext
 · funext i;change (Pi.single (code true p) (1:R):OddVec R I5) (code false (.inl i))=0
   simp [Pi.single_apply,code_inj]
 · funext i;change (Pi.single (code true p) (1:R):OddVec R I5) (code false (.inr i))=0
   simp [Pi.single_apply,code_inj]
theorem pure_lambda_support(x y:Points R)(X Y:M2 R)(k:Fin 4)(p:Ix⊕Fin 4):
 lamForm x y X Y k (code true p)=0:=by
 change residual x y X Y (readBlock false (Pi.single (code true p) 1)) k=0
 rw [pi_basis_no_lambda,map_zero]
 rfl
#print axioms number_odd
#print axioms read_orbit_lambda
#print axioms true_annihilator
#print axioms fifth_unit_read
#print axioms pure_lambda_support
end AdS5CFT4.SUSY.AnalyticWard.Five
