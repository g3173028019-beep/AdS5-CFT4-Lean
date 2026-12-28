import AdS5CFT4.Protected.TraceWordLaplace
import AdS5CFT4.Protected.Mixed22ppFreeCoefficients

/-! Exact all-charge quadratic lowering of the original finite-rank
single-particle primary. The true matrix Laplacian preserves and
lowers the trace-word space by two, so the ordinary quadratic
creation adjoint lands in the complete multiparticle subspace.
Measured positivity gives zero; the center term also vanishes by
the earlier independently proved center annihilator. This is not
an extrapolation of p=4, and needs no restored all-Young closure. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (P tr mat lap centerDeriv)
open scoped Classical ComplexConjugate

theorem projected_lap_ground{N J:ℕ}(hN:J≤N)(hJ:3≤J):
 lap (projectedSingle N J)=0:=by
 let H:=lap (projectedSingle N J)
 have hH:H∈wordSpan N (J-2):=lap_span_mem _ (hom_le_wordSpan _ _ (projected_mem N J))
 have hM:tr N 2*H∈multiSpan N J:=by
  have E:=times_multiSpan (N:=N) (d:=J-2) (k:=2) (by norm_num) (by omega) H hH
  rwa [show 2+(J-2)=J by omega] at E
 have Z:Gaussian.inner (projectedSingle N J) (tr N 2*H)=0:=projection_orthogonal_span hN _ hM
 have K:Gaussian.inner H H=0:=by
  change Gaussian.inner H (lap (projectedSingle N J))=_
  rw [←TraceSplit.adjoint,←AdS5CFT4.Perturbative.BargmannTransport.inner_conj,Z,map_zero]
 exact (Gaussian.inner_self_zero_iff _).mp K

theorem projected_quadratic_ground{N J:ℕ}(hN:J≤N)(hJ:3≤J):
 AdS5CFT4.Protected.OneBridge.lower2 (projectedSingle N J)=0:=by
 unfold AdS5CFT4.Protected.OneBridge.lower2
 rw [projected_lap_ground hN hJ,projected_center_ground hN (by omega)]
 simp [centerDeriv]

lemma raw_trace_homogeneous(N k:ℕ):(tr N k).IsHomogeneous k:=by
 unfold tr
 apply AdS5CFT4.Protected.NumberPrimary.linear_trace
 intro i j
 exact isHomogeneous_X ℂ (i,j)
lemma word_homogeneous(N:ℕ)(ks:List ℕ):(word N ks).IsHomogeneous ks.sum:=by
 induction ks with
 | nil=>exact isHomogeneous_one _ _
 | cons k ks IH=>
  rw [word_cons,List.sum_cons]
  exact (raw_trace_homogeneous N k).mul IH

theorem wordSpan_homogeneous{N J:ℕ}(F:P N)(h:F∈wordSpan N J):F.IsHomogeneous J:=by
 have E:wordSpan N J≤homogeneousSubmodule (Fin N×Fin N) ℂ J:=by
  apply Submodule.span_le.mpr
  rintro G ⟨ks,hp,hs,rfl⟩
  change (word N ks).IsHomogeneous J
  rw [←hs]
  exact word_homogeneous N ks
 exact E h

theorem projected_homogeneous(N J:ℕ):(projectedSingle N J).IsHomogeneous J:=
 wordSpan_homogeneous _ (hom_le_wordSpan _ _ (projected_mem N J))

theorem projected_single_nonzero{N J:ℕ}(hN:J≤N)(hJ:0<J):projectedSingle N J≠0:=by
 intro H
 have E:=projected_value hN hJ
 rw [←valueLin_read,H,map_zero] at E
 exact (show (J:ℂ)≠0 by exact_mod_cast hJ.ne') E.symm

theorem maximal_crossing_spo_zero{N J:ℕ}(hN:J≤N)(hJ:3≤J):
 AdS5CFT4.Protected.OneBridge.crossed2244 (projectedSingle N J)=0:=by
 rw [AdS5CFT4.Protected.OneBridge.actual_crossed2244 (by omega),projected_quadratic_ground hN hJ]
 simp [Gaussian.inner_coeff]

#print axioms projected_lap_ground
#print axioms projected_quadratic_ground
#print axioms maximal_crossing_spo_zero
end AdS5CFT4.Protected.SingleParticle
