import AdS5CFT4.Protected.GravitinoRadialPhysical
import AdS5CFT4.SUSY.SchurIIBKillingWave
/-! Actual nonzero gamma-traceless transverse spin-3/2
polarizations of both radial signs, with vanishing radial
vector component. Their physical coframe connection and
radial equations have been checked independently above.
The standard larger branch gives the usual AdS boundary
dimension; this does not prove completeness of all spin-3/2
boundary conditions or gauge fixing. -/
noncomputable section
namespace AdS5CFT4.Protected.Gravitino
open AdS5CFT4.SUSY.IIBSpin Matrix Finset Complex Real
open scoped BigOperators
def polarization(w:V4):VectorSpin:=fun a=>if a=1 then w else if a=2 then -((ga 2*ga 1) *ᵥw) else 0
lemma ga_one_square:ga 1*ga 1=1:=by rw [ga_square];norm_num [η]
lemma ga_two_square:ga 2*ga 2=1:=by rw [ga_square];norm_num [η]
theorem pol_trace(w:V4):gammaTrace (polarization w)=0:=by
 unfold gammaTrace
 norm_num [Fin.sum_univ_five,polarization]
 rw [Matrix.mulVec_neg,Matrix.mulVec_mulVec,←mul_assoc,ga_two_square,one_mul]
 simp
lemma pol_radial(w:V4):polarization w rid=0:=by norm_num [polarization,rid]
lemma pol_first(w:V4):polarization w 1=w:=by simp [polarization]
lemma pol_eigen(w:V4)(s:ℝ)(h:rGamma *ᵥw=s • w)(a:I):
 rGamma *ᵥpolarization w a=s • polarization w a:=by
 unfold polarization
 by_cases A:a=1
 · simp [A,h]
 by_cases B:a=2
 · subst a
   rw [if_neg (by decide:(2:I)≠1),if_pos rfl,Matrix.mulVec_neg,smul_neg,neg_inj,Matrix.mulVec_mulVec]
   have E:rGamma*(ga 2*ga 1)=(ga 2*ga 1)*rGamma:=by
     calc _=(rGamma*ga 2)*ga 1:=by noncomm_ring
          _= -(ga 2*rGamma)*ga 1:=by rw [show rGamma*ga 2= -(ga 2*rGamma) by rw [ga_r_anti 2 (by decide),neg_neg]]
          _= -(ga 2*(rGamma*ga 1)):=by noncomm_ring
          _=ga 2*(ga 1*rGamma):=by rw [show rGamma*ga 1= -(ga 1*rGamma) by rw [ga_r_anti 1 (by decide),neg_neg],mul_neg,neg_neg]
          _=_:=by noncomm_ring
   rw [E,←Matrix.mulVec_mulVec,h,Matrix.mulVec_smul]
 · simp [A,B,Matrix.mulVec_zero]
lemma flip_nonzero(w:V4)(h:w≠0):ga 1 *ᵥ w≠0:=by
 intro E;apply h
 have F:=congrArg (fun z:V4=>ga 1 *ᵥ z) E
 rw [Matrix.mulVec_mulVec,ga_one_square,Matrix.one_mulVec,Matrix.mulVec_zero] at F
 exact F
lemma flip_eig(w:V4)(s:ℝ)(h:rGamma *ᵥ w=s • w):
 rGamma *ᵥ(ga 1 *ᵥ w)=(-s) • (ga 1 *ᵥ w):=by
 rw [Matrix.mulVec_mulVec,show rGamma*ga 1= -(ga 1*rGamma) by rw [ga_r_anti 1 (by decide),neg_neg],
 Matrix.neg_mulVec,←Matrix.mulVec_mulVec,h,Matrix.mulVec_smul,neg_smul]
theorem actual_eigen_seeds:
 (∃w:V4,w≠0∧rGamma *ᵥw=(1:ℝ) • w)∧(∃w:V4,w≠0∧rGamma *ᵥw=(-1:ℝ) • w):=by
 let q:V4:=Pi.single (Sum.inl (0:AdS5CFT4.SUSY.SchurKK.Two)) 1
 have H:q≠0:=by intro e;have F:=congrFun e (Sum.inl (0:AdS5CFT4.SUSY.SchurKK.Two));simp [q] at F
 have A:rGamma *ᵥpPlus q=(1:ℝ) • pPlus q:=by rw [pPlus_eig,one_smul]
 have B:rGamma *ᵥpMinus q=(-1:ℝ) • pMinus q:=by rw [pMinus_eig,neg_one_smul]
 by_cases E:pPlus q≠0
 · exact ⟨⟨pPlus q,E,A⟩,⟨ga 1 *ᵥpPlus q,flip_nonzero _ E,flip_eig _ 1 A⟩⟩
 · have F:pMinus q≠0:=by
     intro e;apply H
     have K:=pSum q
     simp [not_ne_iff.mp E,e] at K
     exact K.symm
   exact ⟨⟨ga 1 *ᵥpMinus q,flip_nonzero _ F,by simpa using flip_eig _ (-1) B⟩,⟨pMinus q,F,B⟩⟩
/-- Actual indicial equation for a nonzero selected transverse
polarization; the radial power is for orthonormal vector
components, not coordinate vector components. -/
theorem selected_indicial{L z:ℝ}(hL:0<L)(hz:0<z)(m d s:ℝ)(w:V4)
 (hw:w≠0)(he:rGamma *ᵥw=s • w):
 (∀a:I,fiveRS (m:ℂ) a (radialVector d (polarization w) z) (physicalJet L d (polarization w) z) =0)↔
 (d-2)*s=m*L:=by
 constructor
 · intro E
   have H:=E 1
   rw [actual_radial_RS hL hz m d s (polarization w) (pol_trace w) (pol_radial w) (pol_eigen w s he),pol_first] at H
   norm_num [η] at H
   have K:=H.resolve_right hw
   have D:((d-2)*s/L-m)=0:=K.resolve_left (Real.rpow_pos_of_pos hz _).ne'
   exact (div_eq_iff hL.ne').mp (sub_eq_zero.mp D)
 · intro E a
   rw [actual_radial_RS hL hz m d s (polarization w) (pol_trace w) (pol_radial w) (pol_eigen w s he),
     show (d-2)*s/L=m from (div_eq_iff hL.ne').mpr E,sub_self,mul_zero,zero_smul,smul_zero]
/-- Standard dimension of the physical lowest and all selected
higher spin-3/2 modes. The signed mass was derived from the
original ten-dimensional equation separately. -/
theorem selected_dimensions{L z:ℝ}(hL:0<L)(hz:0<z)(k:ℕ)(d:ℝ)(hd:2≤d)(w:V4)(hw:w≠0)(s:ℝ)
 (hs:s=1∨s= -1)(he:rGamma *ᵥw=s • w):
 ((∀a:I,fiveRS (((((k:ℝ)+3/2)/L):ℝ):ℂ) a (radialVector d (polarization w) z)
    (physicalJet L d (polarization w) z)=0)→d=(k:ℝ)+7/2) ∧
 ((∀a:I,fiveRS (((-((k:ℝ)+7/2)/L:ℝ)):ℂ) a (radialVector d (polarization w) z)
    (physicalJet L d (polarization w) z)=0)→d=(k:ℝ)+11/2):=by
 constructor
 · intro h
   have E:=(selected_indicial hL hz (((k:ℝ)+3/2)/L) d s w hw he).mp h
   rw [div_mul_cancel₀ _ hL.ne'] at E
   rcases hs with h|h <;>rw [h] at E <;>linarith [Nat.cast_nonneg (α:=ℝ) k]
 · intro h
   have E:=(selected_indicial hL hz (-((k:ℝ)+7/2)/L) d s w hw he).mp h
   rw [div_mul_cancel₀ _ hL.ne'] at E
   rcases hs with h|h <;>rw [h] at E <;>linarith [Nat.cast_nonneg (α:=ℝ) k]
end AdS5CFT4.Protected.Gravitino
#print axioms AdS5CFT4.Protected.Gravitino.actual_eigen_seeds
#print axioms AdS5CFT4.Protected.Gravitino.selected_indicial
#print axioms AdS5CFT4.Protected.Gravitino.selected_dimensions
