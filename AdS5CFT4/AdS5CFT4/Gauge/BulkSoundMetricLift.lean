import AdS5CFT4.Gauge.BulkSoundCauchyMatrix
import AdS4CFT3.ThermalHairPolarFiniteTransfer

/-! # Reconstructing actual sound metric potentials from the UV
The dimension/gauge-independent finite-interval Volterra theorem is imported
directly from the 4/3 project; no RN coefficients or boundary conditions
are imported. Four slots carry (Htt,Htz,Hzz,Haa); the fifth is constant 1,
homogenizing the true prescribed master derivative. The interval starts
at the actual UV boundary, and may extend arbitrarily close to the horizon. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.Raw
open Complex Filter Set Matrix
open AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
open scoped Topology
def leading4 (v:V) : V4 := fun i=>v i.castSucc
def singleEntry (i j:Fin 5):Mat := (ContinuousLinearMap.proj j).smulRight (Pi.single i (1:ℂ))
private theorem entry_value (i j k:Fin 5) (v:V):singleEntry i j v k=if k=i then v j else 0 := by
  unfold singleEntry;simp [Pi.single_apply,mul_ite]

def transportM (A:Matrix (Fin 4) (Fin 4) ℂ) (B:V4):Mat :=
  (∑i:Fin 4,∑j:Fin 4,A i j•singleEntry i.castSucc j.castSucc)+
  ∑i:Fin 4,B i•singleEntry i.castSucc (Fin.last 4)

theorem active_rows (A:Matrix (Fin 4) (Fin 4) ℂ) (B:V4) (v:V) (k:Fin 4) :
    transportM A B v k.castSucc=(A *ᵥ leading4 v) k+B k*v (Fin.last 4) := by
  unfold transportM;simp [Finset.sum_apply,entry_value,smul_eq_mul,
    Matrix.mulVec,dotProduct,leading4,mul_ite,Fin.castSucc_inj]
theorem constant_row (A:Matrix (Fin 4) (Fin 4) ℂ) (B:V4) (v:V):transportM A B v (Fin.last 4)=0 := by
  have ne (i:Fin 4) : (4:Fin 5)≠i.castSucc:=(Fin.castSucc_ne_last i).symm
  unfold transportM;simp [Finset.sum_apply,entry_value,smul_eq_mul,ne]

private theorem transport_cont {X:Type*} [TopologicalSpace X] {A:X→Matrix (Fin 4) (Fin 4) ℂ} {Vv:X→V4}
    (E:Continuous A) (J:Continuous Vv) : Continuous (fun t=>transportM (A t) (Vv t)):=by
  unfold transportM;apply Continuous.add
  · apply continuous_finsetSum;intro i _;apply continuous_finsetSum;intro j _
    exact (E.matrix_elem i j).smul continuous_const
  · apply continuous_finsetSum;intro i _;exact (((continuous_apply i).comp J).smul continuous_const)

def chartM {R:ℝ} (w q:ℂ) (z:C(Icc 0 R,ℂ)) (F:∀u:Icc 0 R,f (u:ℝ)≠0)
    (D:∀u:Icc 0 R,q^2*(((u:ℝ):ℂ)^2-3)+3*w^2≠0) : Coeff 0 R where
  toFun u:=transportM (eM w q (u:ℝ)) (eZ w q (u:ℝ) (z u))
  continuous_toFun:=by
    obtain ⟨Iv,C⟩:=matrix0_cont F D
    have e : Continuous (fun u:Icc 0 R=>eM w q (u:ℝ)):=Iv.matrix_mul C
    have vv : Continuous (fun u:Icc 0 R=>(![0,0,0,z u]:V4)) := by
      apply continuous_pi;intro i;fin_cases i <;> first | exact z.continuous | exact continuous_const
    have B : Continuous (fun u:Icc 0 R=>eZ w q (u:ℝ) (z u)):=Iv.matrix_mulVec vv
    exact transport_cont e B

/-- True UV metric data, and all three Einstein radial constraints for
any compact subinterval reaching from the UV rim to R<1. -/
theorem from_boundary {R:ℝ} (R0:0≤R) (w q:ℂ) (Zr:C(Icc 0 R,ℂ)) (hv:V4)
    (F:∀u:Icc 0 R,f (u:ℝ)≠0) (D:∀u:Icc 0 R,q^2*(((u:ℝ):ℂ)^2-3)+3*w^2≠0) :
    ∃ h:ℝ→V4,Continuous h ∧ h 0=hv ∧ ∀t:ℝ,∀ ht:t∈Ioo 0 R,
      let z:=Zr ⟨t,ht.1.le,ht.2.le⟩;let d:=slope4 w q t z (h t)
      HasDerivAt h d t ∧ cVec w q t (pack (h t)) (pack d)= ![0,0,0,z] := by
  let M:=chartM w q Zr F D
  let v0:V:=Fin.snoc hv (1:ℂ)
  obtain ⟨W,_,w0⟩:=finite_exterior_germ (z₀:=(0:ℂ)) R0 (M:=fun _=>M) (v:=fun _=>v0) analyticAt_const analyticAt_const
  obtain ⟨L,H⟩:=w0.self_of_nhds
  let sol:=extRad R0 (W 0)
  have C : Continuous sol:=extRad_cont R0 _
  have C0:sol 0=v0:=by rw [show sol 0=W 0 ⟨0,le_rfl,R0⟩ from extRad_at _ ⟨le_rfl,R0⟩];exact L
  have last : ∀u:Icc 0 R,sol (u:ℝ) (Fin.last 4)=1 := by
    intro u
    have U:0≤(u:ℝ):=u.property.1
    let m:=fun t : ℝ=>sol t (Fin.last 4)
    have ck : Continuous m := (continuous_apply _).comp C
    have de (t:ℝ) (e:t∈Ioo 0 (u:ℝ)) : HasDerivAt m (0:ℂ) t := by
      have ht:t∈Ioo 0 R:=⟨e.1,e.2.trans_le u.property.2⟩
      have Y:=H t ht
      have B:HasDerivAt m (((M ⟨t,ht.1.le,ht.2.le⟩) (W 0 ⟨t,ht.1.le,ht.2.le⟩)) (Fin.last 4)) t :=
        hasDerivAt_pi.mp Y (Fin.last 4)
      apply B.congr_deriv;apply constant_row
    have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le U ck.continuousOn de intervalIntegrable_const
    have l:m 0=1 := by change sol 0 (Fin.last 4)=_;rw [C0];exact Fin.snoc_last ..
    apply sub_eq_zero.mp
    change m (u:ℝ)-1=0
    simpa only [intervalIntegral.integral_const,smul_zero,l] using E.symm
  refine ⟨fun r=>leading4 (sol r),?_,?_,?_⟩
  · apply continuous_pi;intro i;exact (continuous_apply i.castSucc).comp C
  · funext i;change sol 0 i.castSucc=hv i;rw [C0];exact Fin.snoc_castSucc ..
  · intro t ht;let u:Icc 0 R:=⟨t,ht.1.le,ht.2.le⟩
    have atT:sol t=W 0 u:=extRad_at _ u.property
    refine ⟨?_,true_row_solve (F u) (D u) _ _⟩
    apply hasDerivAt_pi.mpr;intro i
    have E:HasDerivAt (fun t=>sol t i.castSucc) ((M u (W 0 u)) i.castSucc) t :=
      hasDerivAt_pi.mp (H t ht) i.castSucc
    apply E.congr_deriv
    change transportM _ _ (W 0 u) i.castSucc=_
    rw [active_rows,←atT,last u,mul_one];rfl

#print axioms from_boundary
end AdS5CFT4.Gauge.BulkSound.Raw
