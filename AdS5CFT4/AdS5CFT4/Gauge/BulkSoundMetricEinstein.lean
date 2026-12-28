import AdS5CFT4.Gauge.BulkSoundTrueJet
import AdS5CFT4.Gauge.BulkSoundChartRegularity
import AdS5CFT4.Gauge.BulkSoundMetricLift

/-! # A genuine original Einstein metric for a chosen acoustic master
On every closed radial subchart [0,R] short of the horizon and disjoint from
the apparent divisor, reconstruct a full twice differentiable metric from
UV values and an actual master, keeping its value and both radial jets.
Neither an independently postulated metric nor additional dynamics are inputs. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.Raw
open Complex Filter Set Ix
open scoped Topology

private theorem Z_der {r:ℝ} {H:ℝ→V4} {d:V4} (w q:ℂ) (D:HasDerivAt H d r):
    HasDerivAt (fun x:ℝ=>Z w q x (pack (H x))) (Z1 w q r (pack (H r)) (pack d)) r:=by
  have v:=hasDerivAt_pi.mp D
  have U:HasDerivAt (fun s:ℝ=>(s:ℂ)) 1 r:=(hasDerivAt_id' r).ofReal_comp
  have F:HasDerivAt (fun s:ℝ=>f s) (-2*(r:ℂ)) r:=by
    apply ((hasDerivAt_const r (1:ℂ)).sub (U.pow 2)).congr_deriv;ring
  let A:=(((hasDerivAt_const r (2:ℂ)).sub F).const_mul (q^2)).sub_const (w^2)
  have z:=((((v 1).const_mul (4*w*q)).add ((v 2).const_mul (2*w^2))).add (A.mul (v 3))).add ((F.const_mul (2*q^2)).mul (v 0))
  apply z.congr_deriv;unfold Z1 Z soundZ pack;simp only [Pi.mul_apply,Pi.sub_apply];ring
private theorem Z1_der {r:ℝ} {H D:ℝ→V4} {e:V4} (w q:ℂ) (A:HasDerivAt H (D r) r) (B:HasDerivAt D e r):
    HasDerivAt (fun x:ℝ=>Z1 w q x (pack (H x)) (pack (D x)))
      (Z2 w q r (pack (H r)) (pack (D r)) (pack e)) r:=by
  have U:HasDerivAt (fun s:ℝ=>(s:ℂ)) 1 r:=(hasDerivAt_id' r).ofReal_comp
  have a:=hasDerivAt_pi.mp A
  have Z:=(Z_der w q B).add (((U.const_mul 2).mul_const (q^2)).mul ((a 3).sub ((a 0).const_mul 2)))
  apply Z.congr_deriv;unfold Z2 Z1 pack;simp only [Pi.mul_apply,Pi.sub_apply];ring

theorem true_metric_chart {R:ℝ} (R0:0≤R) (w q:ℂ) (v:V4)
    {Q T U:ℝ→ℂ} (Q0:Z w q 0 (pack v)=Q 0) (Qcon:ContinuousOn Q (Icc 0 R)) (Tcon:ContinuousOn T (Icc 0 R))
    (J:∀r∈Ioo (0:ℝ) R,HasDerivAt Q (T r) r ∧ HasDerivAt T (U r) r ∧ master w q r (Q r) (T r) (U r)=0)
    (F:∀r:Icc 0 R,f (r:ℝ)≠0) (N:∀r:Icc 0 R,q^2*(((r:ℝ):ℂ)^2-3)+3*w^2≠0) :
    ∃ H D:ℝ→V4,Continuous H ∧ H 0=v ∧ (∀r∈Icc (0:ℝ) R,Z w q r (pack (H r))=Q r) ∧
      ∀r∈Ioo (0:ℝ) R, HasDerivAt H (D r) r ∧ ∃ e:V4,HasDerivAt D e r ∧
        let s:=pack (H r);let d:=pack (D r);let a:=pack e
        ein w q r s d a t t=0 ∧ ein w q r s d a t z=0 ∧ ein w q r s d a z z=0 ∧
        ein w q r s d a x x=0 ∧ Euu w q r s d a=0 ∧ Ec w q r s d=0 ∧ E0r w q r s d=0 ∧ E1r w q r s d=0 := by
  let src:C(Icc 0 R,ℂ):=⟨fun r=>T (r:ℝ),continuousOn_iff_continuous_restrict.mp Tcon⟩
  obtain ⟨H,CH,H0,Y⟩:=from_boundary R0 w q src v F N
  let D:=fun r:ℝ=>slope4 w q r (T r) (H r)
  have row (r:ℝ) (h:r∈Ioo (0:ℝ) R) : HasDerivAt H (D r) r ∧ Ec w q r (pack (H r)) (pack (D r))=0 ∧
      E0r w q r (pack (H r)) (pack (D r))=0 ∧ E1r w q r (pack (H r)) (pack (D r))=0 ∧
      Z1 w q r (pack (H r)) (pack (D r))=T r := by
    obtain ⟨d,s⟩:=Y r h
    exact ⟨d,congrFun s 0,congrFun s 1,congrFun s 2,congrFun s 3⟩
  let M:=fun r:ℝ=>Z w q r (pack (H r))-Q r
  have cm:ContinuousOn M (Icc 0 R):=by
    apply ContinuousOn.sub _ Qcon;unfold Z soundZ f pack;fun_prop
  have mz:M 0=0:=by simp [M,H0,Q0]
  have same (r:ℝ) (h:r∈Icc (0:ℝ) R) : Z w q r (pack (H r))=Q r := by
    have de (t:ℝ) (ht:t∈Ioo 0 r): HasDerivAt M 0 t:=by
      have it:t∈Ioo 0 R:=⟨ht.1,ht.2.trans_le h.2⟩
      obtain ⟨d,_,_,_,z⟩:=row t it
      apply ((Z_der w q d).sub (J t it).1).congr_deriv;rw [z,sub_self]
    have b:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.1 (cm.mono (Icc_subset_Icc_right h.2)) de intervalIntegrable_const
    apply sub_eq_zero.mp
    change M r =0
    simpa [mz] using b.symm
  refine ⟨H,D,CH,H0,same,?_⟩;intro r h
  obtain ⟨hr,r0,rt,rz,z1⟩:=row r h
  let p:Icc 0 R:=⟨r,h.1.le,h.2.le⟩
  have dD:DifferentiableAt ℝ D r:=slope_regular (F p) (N p) hr.differentiableAt (J r h).2.1.differentiableAt
  let e:=deriv D r
  have dh:HasDerivAt D e r:=dD.hasDerivAt
  have ze:(fun x:ℝ=>Z1 w q x (pack (H x)) (pack (D x)))=ᶠ[𝓝 r] T := by
    filter_upwards [Ioo_mem_nhds h.1 h.2] with x hx;exact (row x hx).2.2.2.2
  have z2:Z2 w q r (pack (H r)) (pack (D r)) (pack e)=U r := (Z1_der w q hr dh).unique ((J r h).2.1.congr_of_eventuallyEq ze)
  have rows:∀ᶠ x:ℝ in 𝓝 r,Ec w q x (pack (H x)) (pack (D x))=0 ∧ E0r w q x (pack (H x)) (pack (D x))=0 ∧
      E1r w q x (pack (H x)) (pack (D x))=0:=by
    filter_upwards [Ioo_mem_nhds h.1 h.2] with x hx;obtain ⟨_,a,b,c,_⟩:=row x hx;exact ⟨a,b,c⟩
  have m:master w q r (Z w q r (pack (H r))) (Z1 w q r (pack (H r)) (pack (D r)))
      (Z2 w q r (pack (H r)) (pack (D r)) (pack e))=0:=by rw [same r p.property,z1,z2];exact (J r h).2.2
  have n:3*w^2+q^2*((r:ℂ)^2-3)≠0:=by rw [add_comm];exact N p
  obtain ⟨a,b,c,d,g⟩:=true_local_Einstein (ofReal_ne_zero.mpr h.1.ne') (F p) n hr dh rows m
  exact ⟨hr,e,dh,a,b,c,d,g,r0,rt,rz⟩
#print axioms true_metric_chart
end AdS5CFT4.Gauge.BulkSound.Raw
