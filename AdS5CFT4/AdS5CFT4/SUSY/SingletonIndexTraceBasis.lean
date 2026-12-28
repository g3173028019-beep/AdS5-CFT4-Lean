import AdS5CFT4.SUSY.SingletonIndexPacket
import Mathlib.Topology.Algebra.InfiniteSum.Real
/-! Reindex the actual harmonic occupation basis by two nonnegative
dotted occupations and a finite exterior subset. Absolute convergence
justifies grouping; the resulting infinite sum is the real free
Q-cohomology supertrace, not a guessed letter expression. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.IndexDifferential
open Finset
def extFor(nm:ℕ×ℕ):Finset (Finset (Fin 4)):=allowedExt.filter (fun s=>s.card≤nm.1+nm.2+2)
abbrev HarmSigma:=Σnm:ℕ×ℕ,↥(extFor nm)
def paramSigmaEquiv:HarmParams≃HarmSigma where
 toFun p:=⟨(p.val.2.1,p.val.2.2),⟨p.val.1,Finset.mem_filter.mpr
    ⟨(allowedExt_iff _).2 p.property.1,p.property.2⟩⟩⟩
 invFun a:=⟨(a.2.val,a.1.1,a.1.2),⟨(allowedExt_iff _).1 (Finset.mem_filter.mp a.2.property).1,
   (Finset.mem_filter.mp a.2.property).2⟩⟩
 left_inv p:=by cases p;rfl
 right_inv a:=by cases a;rfl
def harmSigmaEquiv:HarmOcc≃HarmSigma:=harmParamEquiv.trans paramSigmaEquiv
def signedOcc(x y:ℂ)(u:Fin 3→ℂ)(t:HarmOcc):ℂ:=
 (-1:ℂ)^t.val.2.card*occMono x y u t.val
def sigmaTerm(x y:ℂ)(u:Fin 3→ℂ)(a:HarmSigma):ℂ:=
 (-1:ℂ)^a.2.val.card*occMono x y u (paramOcc a.2.val a.1.1 a.1.2,a.2.val)
lemma signed_reindex(x y:ℂ)(u:Fin 3→ℂ)(a:HarmSigma):
 signedOcc x y u (harmSigmaEquiv.symm a)=sigmaTerm x y u a:=rfl
lemma sigmaTerm_abs(x y:ℂ)(hx:x≠0)(hy:y≠0)(u:Fin 3→ℂ)(a:HarmSigma):
 ‖sigmaTerm x y u a‖=‖x^2‖^a.1.1*‖y^2‖^a.1.2*‖stemMono x y u a.2.val‖:=by
 unfold sigmaTerm
 rw [actual_param_mono x y hx hy u _ _ _ (Finset.mem_filter.mp a.2.property).2]
 simp [norm_mul,norm_pow]
lemma packet_row(x y:ℂ)(u:Fin 3→ℂ)(nm:ℕ×ℕ):
 (∑'s:↥(extFor nm),sigmaTerm x y u ⟨nm,s⟩)=packet x y u nm.1 nm.2:=by
 rw [tsum_fintype]
 change (∑s:↥(extFor nm),(-1:ℂ)^s.val.card*occMono x y u (paramOcc s.val nm.1 nm.2,s.val))=_
 rw [←Finset.attach_eq_univ,Finset.sum_attach (extFor nm) (fun s:Finset (Fin 4)=>(-1:ℂ)^s.card*occMono x y u (paramOcc s nm.1 nm.2,s))]
 unfold extFor packet
 rw [Finset.sum_filter]
def boundStem(x y:ℂ)(u:Fin 3→ℂ):ℝ:=∑s∈allowedExt,‖stemMono x y u s‖
lemma sigma_row_bound(x y:ℂ)(hx:x≠0)(hy:y≠0)(u:Fin 3→ℂ)(nm:ℕ×ℕ):
 (∑'s:↥(extFor nm),‖sigmaTerm x y u ⟨nm,s⟩‖)≤
  (‖x^2‖^nm.1*‖y^2‖^nm.2)*boundStem x y u:=by
 rw [tsum_fintype]
 simp_rw [sigmaTerm_abs x y hx hy u]
 rw [←Finset.mul_sum,←Finset.attach_eq_univ,Finset.sum_attach (extFor nm) (fun s:Finset (Fin 4)=> ‖stemMono x y u s‖)]
 gcongr
 exact sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
   (fun s _ _=>norm_nonneg _)
theorem sigma_absolute(x y:ℂ)(hx:x≠0)(hy:y≠0)(u:Fin 3→ℂ)(xp:‖x^2‖<1)(yq:‖y^2‖<1):
 Summable (fun a:HarmSigma=>‖sigmaTerm x y u a‖):=by
 rw [summable_sigma_of_nonneg (fun _=>norm_nonneg _)]
 refine ⟨fun nm=>summable_of_hasFiniteSupport (Set.toFinite _),?_⟩
 have X:=summable_geometric_of_lt_one (norm_nonneg (x^2)) xp
 have Y:=summable_geometric_of_lt_one (norm_nonneg (y^2)) yq
 have G:=X.mul_of_nonneg Y (fun n=>by positivity) (fun m=>by positivity)
 exact Summable.of_nonneg_of_le (fun _=>tsum_nonneg (fun _=>norm_nonneg _))
   (sigma_row_bound x y hx hy u) (G.mul_right (boundStem x y u))
def actualIndex(x y:ℂ)(u:Fin 3→ℂ):ℂ:=∑'t:HarmOcc,signedOcc x y u t
theorem actual_absolute(x y:ℂ)(hx:x≠0)(hy:y≠0)(u:Fin 3→ℂ)(xp:‖x^2‖<1)(yq:‖y^2‖<1):
 Summable (fun t:HarmOcc=>‖signedOcc x y u t‖):=by
 apply (harmSigmaEquiv.symm.summable_iff).1
 exact (sigma_absolute x y hx hy u xp yq).congr (fun a=>by change ‖sigmaTerm x y u a‖=‖signedOcc x y u (harmSigmaEquiv.symm a)‖;rw [signed_reindex])
theorem actual_index_grouped(x y:ℂ)(hx:x≠0)(hy:y≠0)(u:Fin 3→ℂ)(xp:‖x^2‖<1)(yq:‖y^2‖<1):
 actualIndex x y u=∑'nm:ℕ×ℕ,packet x y u nm.1 nm.2:=by
 unfold actualIndex
 rw [←harmSigmaEquiv.symm.tsum_eq (signedOcc x y u)]
 simp_rw [signed_reindex]
 rw [(sigma_absolute x y hx hy u xp yq).of_norm.tsum_sigma]
 simp_rw [packet_row]
#print axioms harmSigmaEquiv
#print axioms sigma_absolute
#print axioms actual_absolute
#print axioms actual_index_grouped
end AdS5CFT4.SUSY.Singleton.IndexDifferential
