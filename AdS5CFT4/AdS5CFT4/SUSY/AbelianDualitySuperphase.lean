import AdS5CFT4.SUSY.AbelianDualityChiral
import AdS5CFT4.SUSY.OnShell
import AdS5CFT4.SUSY.AnalyticWardPhase
import Mathlib.Analysis.Complex.Polynomial.Basic
/-! The independent four-dimensional on-shell N=4 supercharge
action under the physically measured chiral photon phase.
A choice v²=emPhase scales the actual degree-k exterior
Fock vector by v² v^{-k}; neutral degree-two scalars and
opposite helicities then have the correct phases. The
actual exterior wedge/insertion supercharges transform as
v^{-1} and v, preserving the translation anticommutator.
This is not an IIB spinor phase used to infer SYM, nor an
assertion of nonabelian quantum bonus symmetry. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.AbelianDual
open AdS5CFT4.SUSY
def multipletPhase(v:ℂ):Multiplet→Multiplet:=fun Ψ=>v^2 • AnalyticWard.phase (fun _ :Fin 4=>v⁻¹) Ψ
lemma actual_degree_phase(v:ℂ)(s:Finset (Fin 4)):
 multipletPhase v (AnalyticWard.grassBasis (R:=ℂ) s)=
 (v^2*(v⁻¹)^s.card) • AnalyticWard.grassBasis (R:=ℂ) s:=by
 unfold multipletPhase
 rw [AnalyticWard.phase_basis,smul_smul,AnalyticWard.phaseWeight]
 simp
lemma phase_degree_read(v:ℂ)(hv:v≠0)(k:Fin 5):
 v^2*(v⁻¹)^k.val=(![v^2,v,1,v⁻¹,(v⁻¹)^2]:Fin 5→ℂ) k:=by
 fin_cases k <;>norm_num [inv_pow] <;>field_simp [hv] <;>ring
-- Natural contraction under an actual exterior algebra map.
lemma contraction_natural(f:RVector→ₗ[ℂ] RVector)(g:Module.Dual ℂ RVector)(Ψ:Multiplet):
 CliffordAlgebra.contractLeft g (ExteriorAlgebra.map f Ψ)=
 ExteriorAlgebra.map f (CliffordAlgebra.contractLeft (g.comp f) Ψ):=by
 induction Ψ using CliffordAlgebra.left_induction with
 | algebraMap r => simp
 | add _ _ h k => simp [map_add,h,k]
 | ι_mul y w h =>
   simp only [map_mul,ExteriorAlgebra.map_apply_ι,CliffordAlgebra.contractLeft_ι_mul,map_sub,map_smul,LinearMap.comp_apply] at h ⊢
   rw [h]
lemma basis_scale(v:ℂ)(a:Fin 4):
 AnalyticWard.diagonalScale (R:=ℂ) (fun _ :Fin 4=>v⁻¹) (rBasis a)=v⁻¹ • rBasis a:=by
 ext i
 change v⁻¹*rBasis a i=v⁻¹*rBasis a i
 rfl
lemma covector_scale(v:ℂ)(a:Fin 4):
 (rCovector a).comp (AnalyticWard.diagonalScale (R:=ℂ) (fun _ :Fin 4=>v⁻¹))=v⁻¹ • rCovector a:=by
 ext w;rfl
lemma wedge_phase(v:ℂ)(a:Fin 4)(Ψ:Multiplet):
 multipletPhase v (wedge (rBasis a) Ψ)=v⁻¹ • wedge (rBasis a) (multipletPhase v Ψ):=by
 unfold multipletPhase AnalyticWard.phase wedge
 rw [map_mul,ExteriorAlgebra.map_apply_ι,basis_scale,map_smul,smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul]
 congr 1;ring
lemma insert_phase(v:ℂ)(hv:v≠0)(a:Fin 4)(Ψ:Multiplet):
 multipletPhase v (insert (rCovector a) Ψ)=v • insert (rCovector a) (multipletPhase v Ψ):=by
 unfold multipletPhase AnalyticWard.phase insert
 rw [map_smul,contraction_natural,covector_scale]
 simp only [map_smul,LinearMap.smul_apply,smul_smul]
 congr 1
 field_simp [hv]
lemma multipletPhase_smul(v c:ℂ)(Ψ:Multiplet):
 multipletPhase v (c • Ψ)=c • multipletPhase v Ψ:=by
 unfold multipletPhase
 simp only [map_smul,smul_smul]
 congr 1;ring
theorem actual_Q_phase(v:ℂ)(ls:Weyl)(α:Fin 2)(a:Fin 4)(Ψ:Multiplet):
 multipletPhase v (q ls α a Ψ)=v⁻¹ • q ls α a (multipletPhase v Ψ):=by
 unfold q
 rw [multipletPhase_smul,wedge_phase,smul_smul,smul_smul]
 congr 1;ring
theorem actual_Qbar_phase(v:ℂ)(hv:v≠0)(lt:Weyl)(d:Fin 2)(a:Fin 4)(Ψ:Multiplet):
 multipletPhase v (qbar lt d a Ψ)=v • qbar lt d a (multipletPhase v Ψ):=by
 unfold qbar
 rw [multipletPhase_smul,insert_phase v hv,smul_smul,smul_smul]
 congr 1;ring
theorem actual_spin_lift_exists(M:SL)(x:ℝ){y:ℝ}(h:0<y):
 ∃v:ℂ,v^2=emPhase M x y∧‖v‖=1:=by
 obtain ⟨v,V⟩:=IsAlgClosed.exists_pow_nat_eq (emPhase M x y) (n:=2) (by decide)
 have H:=congrArg norm V
 rw [norm_pow,actual_phase_unit M x h] at H
 exact ⟨v,V,by nlinarith [norm_nonneg v]⟩
#print axioms actual_degree_phase
#print axioms wedge_phase
#print axioms insert_phase
#print axioms actual_Q_phase
#print axioms actual_Qbar_phase
#print axioms actual_spin_lift_exists
end AdS5CFT4.SUSY.AbelianDual
