import AdS5CFT4.SUSY.CoulombMassiveConservation
/-! Actual nonchiral delta^4(Q) delta^4(Qtilde) numerator
for 4 massive W multiplets on one collinear Coulomb vev.
Dennen--Huang--Siegel arXiv:0910.2688 Eq.(4.3);
arXiv:1405.7248 Eq.(4.8), (4.12), dimensional reduction
to 4d. We prove the two multiplication and two signed
contraction Ward systems on this literal exterior
polynomial. The color-ordered tree dynamical
prefactor -i/(s t) is a cited source input, not a
deduction from Ward alone. -/
noncomputable section
open Matrix BigOperators Finset
namespace AdS5CFT4.SUSY.CoulombHelicity
open AdS5CFT4.SUSY.TensorSpin
variable {n:ℕ}

def factorOrder:Fin 2×Fin 4≃Fin 8:=finProdFinEquiv
def factors(L:Frames n)(j:Fin 8):Legs n:=
 chargeVec L (factorOrder.symm j).1 (factorOrder.symm j).2
def delta8(L:Frames n):Poly n:=ExteriorAlgebra.ιMulti ℂ 8 (factors L)
theorem actual_multiplicative_ward(L:Frames n)(s:Fin 2)(a:Fin 4):
 Q L s a (delta8 L)=0:=by
 have E:=ExteriorAlgebra.ι_mul_prod_list (R:=ℂ) (factors L) (factorOrder (s,a))
 simpa only [factors,delta8,Q,ExteriorAlgebra.ιMulti_apply,Equiv.symm_apply_apply] using E
private theorem contract_prod_zero {V:Type*}[AddCommGroup V][Module ℂ V]
 (f:Module.Dual ℂ V){m:ℕ}(v:Fin m→V)(h:∀j,f (v j)=0):
 CliffordAlgebra.contractLeft f (ExteriorAlgebra.ιMulti ℂ m v)=0:=by
 induction m with
 | zero=>simp
 | succ m ih=>
  rw [ExteriorAlgebra.ιMulti_succ_apply,CliffordAlgebra.contractLeft_ι_mul,
   h 0,zero_smul,ih (Matrix.vecTail v) (fun j=>h j.succ),mul_zero,sub_zero]
theorem actual_contractive_ward(L:Frames n)(H:∀s a b,totalBracket L s a b=0)
 (s:Fin 2)(a:Fin 4):D L s a (delta8 L)=0:=by
 apply contract_prod_zero
 intro j
 rw [factors,actual_dual_pair,H]
 split <;>rfl
lemma totalBracket_read(L:Frames 4)(p:Fin 4→Momentum6)(H:framesPhysical L p)(s:Fin 2)(a b:Fin 4):
 totalBracket L s a b=chiralMomentum p s a b:=by
 unfold totalBracket chiralMomentum
 simp only [Matrix.sum_apply]
 apply sum_congr rfl;intro i _
 fin_cases s
 · simpa using congrArg (fun M:M4=>M a b) (H i).1
 · simpa using congrArg (fun M:M4=>M a b) (H i).2
theorem actual_dressed_Ward(L:Frames 4)(p:Fin 4→Momentum6)(H:framesPhysical L p)
 (C:total6 p=zero6)(k:ℂ)(s:Fin 2)(a:Fin 4):
 Q L s a (k • delta8 L)=0∧D L s a (k • delta8 L)=0:=by
 have E:∀s a b,totalBracket L s a b=0:=by
  intro s a b
  rw [totalBracket_read L p H,actual_zero_brackets p C]
  rfl
 constructor
 · unfold Q
   rw [mul_smul_comm]
   change k • Q L s a (delta8 L)=0
   rw [actual_multiplicative_ward,smul_zero]
 · rw [map_smul,actual_contractive_ward L E,smul_zero]

def sInv(p:Fin 4→Momentum6):ℝ:=sq6 (add6 (p 0) (p 1))
def tInv(p:Fin 4→Momentum6):ℝ:=sq6 (add6 (p 1) (p 2))
def sourceTree(L:Frames 4)(p:Fin 4→Momentum6):Poly 4:=
 (-Complex.I/((sInv p:ℂ)*(tInv p:ℂ))) • delta8 L
theorem actual_source_Ward(L:Frames 4)(p:Fin 4→Momentum6)(H:framesPhysical L p)
 (C:total6 p=zero6)(s:Fin 2)(a:Fin 4):
 Q L s a (sourceTree L p)=0∧D L s a (sourceTree L p)=0:=
 actual_dressed_Ward L p H C _ s a
theorem actual_collinear_W_Ward {N:ℕ}(v:Fin N→ℝ)(colors:Fin 4→Fin N)(p:Fin 4→FourMomentum)
 (H:∀i,rootCharge v colors i≠0)(N0:∀i,sq6 (rootMomentum v colors p i)=0)(C:conserved4 p):
 ∃L:Frames 4,framesPhysical L (rootMomentum v colors p)∧
   ∀s a,Q L s a (sourceTree L (rootMomentum v colors p))=0∧
    D L s a (sourceTree L (rootMomentum v colors p))=0:=by
 obtain ⟨L,E⟩:=actual_all_frames v colors p H N0
 exact ⟨L,E,fun s a=>actual_source_Ward L _ E (actual_root_momentum_conservation v colors p C) s a⟩
#print axioms actual_dressed_Ward
#print axioms actual_collinear_W_Ward
end AdS5CFT4.SUSY.CoulombHelicity
