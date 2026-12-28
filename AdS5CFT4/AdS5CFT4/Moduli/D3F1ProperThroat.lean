import AdS5CFT4.Moduli.D3MultiThroatScales
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
namespace AdS5CFT4.Moduli.Multi.F1Proper
open Real Filter Set Finset MeasureTheory
open scoped Topology Interval BigOperators

def root4 (h:ℝ):ℝ:=sqrt (sqrt h)
def rayWarp {N:ℕ}(h:ℝ)(P:Fin N→D3Transverse)(Q:Fin N→ℝ)(j:Fin N)(v:D3Transverse)(r:ℝ):ℝ:=
  multiWarp h P Q (P j+r • v)
def properDensity(h:ℝ)(v:D3Transverse):ℝ:=sqrt (inducedWorldsheet h 0 v 1 1)
lemma unit_proper_density (h:ℝ)(v:D3Transverse)(vn:‖v‖=1):properDensity h v=root4 h:=by
  simp [properDensity,inducedWorldsheet,root4,vn]
lemma root4_scale {r:ℝ}(rp:0<r)(h:ℝ):root4 (r^4*h)=r*root4 h:=by
  unfold root4
  rw [sqrt_mul (pow_nonneg rp.le 4),show r^4=(r^2)^2 by ring,
    sqrt_sq (sq_nonneg r),sqrt_mul (sq_nonneg r),sqrt_sq rp.le]
lemma pure_throat_density {r:ℝ}(rp:0<r)(Q:ℝ):root4 (Q/r^4)=root4 Q/r:=by
  have E:=root4_scale rp (Q/r^4)
  rw [show r^4*(Q/r^4)=Q by field_simp [rp.ne'] ] at E
  apply (eq_div_iff rp.ne').mpr
  simpa [mul_comm] using E.symm
theorem actual_local_length_density {N:ℕ}(h:ℝ)(P:Fin N→D3Transverse)(Q:Fin N→ℝ)
   (j:Fin N)(sep:Function.Injective P)(v:D3Transverse)(vn:‖v‖=1):
   Tendsto (fun r:ℝ=>r*properDensity (rayWarp h P Q j v r) v) (𝓝[>]0) (𝓝 (root4 (Q j))) :=by
  have V:v≠0:=by intro e;rw [e,norm_zero] at vn;norm_num at vn
  have L:Tendsto (fun r:ℝ=>localWarp h P Q j r v) (𝓝[>]0) (𝓝 (Q j)):=by
    simpa [vn] using localWarp_limit h P Q j sep v V
  have C:Continuous root4:=by unfold root4;fun_prop
  apply (C.continuousAt.tendsto.comp L).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with r hr
  change root4 (localWarp h P Q j r v)=r*properDensity (rayWarp h P Q j v r) v
  rw [localWarp,root4_scale (show 0<r from hr),unit_proper_density _ _ vn]
  rfl
lemma warp_ray_cont {N:ℕ}(h:ℝ)(P:Fin N→D3Transverse)(Q:Fin N→ℝ)(j:Fin N)(v:D3Transverse)
   (s:Set ℝ)(reg:∀r∈s,P j+r • v∉range P):ContinuousOn (rayWarp h P Q j v) s:=by
  unfold rayWarp multiWarp
  apply continuousOn_const.add
  change ContinuousOn (fun r:ℝ=>∑a:Fin N,Q a/‖P j+r • v-P a‖^4) s
  apply continuousOn_finsetSum
  intro a _
  have C:Continuous (fun r:ℝ=>‖P j+r • v-P a‖^4):=by fun_prop
  exact continuousOn_const.div C.continuousOn (fun r hr=>pow_ne_zero 4 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun e=>reg r hr ⟨a,e.symm⟩))))
lemma physical_point_lower {N:ℕ}{h r:ℝ}(h0:0≤h)(rp:0<r)(P:Fin N→D3Transverse)(Q:Fin N→ℝ)
   (qp:∀a,0<Q a)(j:Fin N)(v:D3Transverse)(vn:‖v‖=1):
   root4 (Q j)/r≤properDensity (rayWarp h P Q j v r) v:=by
  rw [unit_proper_density _ _ vn,←pure_throat_density rp]
  unfold root4
  apply sqrt_le_sqrt
  apply sqrt_le_sqrt
  unfold rayWarp multiWarp
  have S:Q j/‖P j+r • v-P j‖^4≤∑a:Fin N,Q a/‖P j+r • v-P a‖^4:=
     single_le_sum (fun a _=>div_nonneg (qp a).le (pow_nonneg (norm_nonneg _) _)) (mem_univ j)
  rw [show P j+r • v-P j=r • v by abel,norm_smul,Real.norm_eq_abs,abs_of_pos rp,vn,mul_one] at S
  exact S.trans (le_add_of_nonneg_left h0)
def properLength {N:ℕ}(h:ℝ)(P:Fin N→D3Transverse)(Q:Fin N→ℝ)(j:Fin N)(v:D3Transverse)(e R:ℝ):ℝ:=
  ∫r in e..R,properDensity (rayWarp h P Q j v r) v
theorem true_cutoff_length_lower {N:ℕ}{h e R:ℝ}(h0:0≤h)(ep:0<e)(er:e≤R)
  (P:Fin N→D3Transverse)(Q:Fin N→ℝ)(qp:∀a,0<Q a)(j:Fin N)(v:D3Transverse)(vn:‖v‖=1)
  (reg:∀r∈Icc e R,P j+r • v∉range P):
  root4 (Q j)*log (R/e)≤properLength h P Q j v e R:=by
  have C:ContinuousOn (fun r=>properDensity (rayWarp h P Q j v r) v) (Icc e R):=by
    simp_rw [unit_proper_density _ _ vn]
    unfold root4
    exact ((warp_ray_cont h P Q j v _ reg).sqrt).sqrt
  have B:ContinuousOn (fun r:ℝ=>root4 (Q j)/r) (Icc e R):=
    continuousOn_const.div continuousOn_id (fun r hr=>(ep.trans_le hr.1).ne')
  have H:=intervalIntegral.integral_mono_on (μ:=volume) er (B.intervalIntegrable_of_Icc er)
    (C.intervalIntegrable_of_Icc er) (fun r hr=>physical_point_lower h0 (ep.trans_le hr.1) P Q qp j v vn)
  rw [show (∫r in e..R,root4 (Q j)/r)=root4 (Q j)*log (R/e) by
    simp_rw [div_eq_mul_inv];rw [intervalIntegral.integral_const_mul,integral_inv_of_pos ep (ep.trans_le er)]; rfl ] at H
  exact H
theorem actual_proper_length_infinite {N:ℕ}{h R:ℝ}(h0:0≤h)(Rp:0<R)
  (P:Fin N→D3Transverse)(Q:Fin N→ℝ)(qp:∀a,0<Q a)(j:Fin N)(v:D3Transverse)(vn:‖v‖=1)
  (reg:∀r∈Ioc (0:ℝ) R,P j+r • v∉range P):
  Tendsto (fun e:ℝ=>properLength h P Q j v e R) (𝓝[>]0) atTop:=by
  have lp:0<root4 (Q j):=sqrt_pos.mpr (sqrt_pos.mpr (qp j))
  have L:Tendsto (fun e:ℝ=> -log e) (𝓝[>]0) atTop:=tendsto_neg_atTop_iff.mpr tendsto_log_nhdsGT_zero
  rw [tendsto_atTop] at L ⊢
  intro b
  filter_upwards [L (b/root4 (Q j)-log R),Ioo_mem_nhdsGT Rp] with e he hr
  have J:=true_cutoff_length_lower h0 hr.1 hr.2.le P Q qp j v vn
      (fun r rr=>reg r ⟨hr.1.trans_le rr.1,rr.2⟩)
  rw [log_div Rp.ne' hr.1.ne'] at J
  have A:=mul_le_mul_of_nonneg_left he lp.le
  have B:root4 (Q j)*(b/root4 (Q j)-log R)=b-root4 (Q j)*log R:=by
    field_simp [lp.ne'] <;>ring
  rw [B] at A
  linarith
theorem same_segment_boundary_energy {N:ℕ}{h e R:ℝ}(Np:0<N)(h0:0≤h)(er:e≤R)
  (α:ℝ)(P:Fin N→D3Transverse)(Q:Fin N→ℝ)(qp:∀a,0<Q a)(j:Fin N)(v:D3Transverse)(vn:‖v‖=1)
  (reg:∀r∈Icc e R,P j+r • v∉range P):
  stringTension α*(∫r in e..R,stringSpeed (rayWarp h P Q j v r) 0 v)=stringTension α*(R-e):=by
  congr 1
  calc
    _=∫r in e..R,(1:ℝ):=by
      apply intervalIntegral.integral_congr;intro r hr
      rw [uIcc_of_le er] at hr
      change stringSpeed (multiWarp h P Q (P j+r • v)) 0 v=1
      rw [transverse_speed (multiWarp_positive Np h0 P Q qp _ (reg r hr)),vn]
    _=_:=by simp
#print axioms actual_local_length_density
#print axioms actual_proper_length_infinite
#print axioms same_segment_boundary_energy
end AdS5CFT4.Moduli.Multi.F1Proper
