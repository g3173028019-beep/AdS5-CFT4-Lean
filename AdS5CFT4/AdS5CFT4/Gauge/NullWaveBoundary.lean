import AdS5CFT4.Gauge.NullWaveWork
/-! Controlled removal of actual Stokes regulators. The UV
contribution is the lower-face integral of the square of the
original vacuum extension, not an imported CFT entropy coefficient.
All remaining face fluxes must decay and the lower face must
converge in square mass to the specified compact boundary cut.
These independent regularity/decay conditions are explicit. -/
noncomputable section
namespace AdS5CFT4.Gauge.NullWave
open Real Set MeasureTheory Filter
open scoped Topology
open AdS5CFT4.Gauge.NullPlane
open AdS5CFT4.Moduli.Shape (grad regular)
def faceSet (l u:CutW)(i:Fin 3):Set (Fin 2→ℝ):=Icc (i.removeNth l) (i.removeNth u)
def facePoint (i:Fin 3)(z:ℝ)(p:Fin 2→ℝ):CutW:=i.insertNth z p
theorem face_point_cont (i:Fin 3)(z:ℝ):Continuous (facePoint i z):=by
  unfold facePoint
  exact continuous_pi (fun j=>by
    by_cases h:j=i
    · subst j;simpa only [Fin.insertNth_apply_same] using (continuous_const : Continuous (fun _ : Fin 2→ℝ=>z))
    · obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq h
      simp only [Fin.insertNth_apply_succAbove]
      exact continuous_apply _)
theorem face_point_mem {l u:CutW}(box:l≤u)(i:Fin 3){z:ℝ}(hz:z=l i∨z=u i)
    {p:Fin 2→ℝ}(hp:p∈faceSet l u i):facePoint i z p∈Icc l u:=by
  constructor <;>intro j
  · by_cases h:j=i
    · subst j;unfold facePoint;simp only [Fin.insertNth_apply_same]
      rcases hz with rfl|rfl
      · exact le_rfl
      · exact box i
    · obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq h
      simpa [facePoint,Fin.removeNth] using hp.1 k
  · by_cases h:j=i
    · subst j;unfold facePoint;simp only [Fin.insertNth_apply_same]
      rcases hz with rfl|rfl
      · exact box i
      · exact le_rfl
    · obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq h
      simpa [facePoint,Fin.removeNth] using hp.2 k
def derivativeFace (F:CutW→ℝ)(l u:CutW)(i:Fin 3)(z:ℝ):ℝ:=
  ∫p in faceSet l u i,(facePoint i z p) 0*F (facePoint i z p)*grad F (facePoint i z p) i
def squareFace (F:CutW→ℝ)(l u:CutW)(i:Fin 3)(z:ℝ):ℝ:=
  ∫p in faceSet l u i,(F (facePoint i z p))^2
def derivativeFlux (F:CutW→ℝ)(l u:CutW):ℝ:=
  ∑i:Fin 3,(derivativeFace F l u i (u i)-derivativeFace F l u i (l i))
theorem actual_face {F:CutW→ℝ}{l u:CutW}(box:l≤u)(C:regular (Icc l u) F)
    (i:Fin 3){z:ℝ}(hz:z=l i∨z=u i):
    (∫p in faceSet l u i,current F i (facePoint i z p))=
      derivativeFace F l u i z-2*radialDelta i*squareFace F l u i z:=by
  have M:MapsTo (facePoint i z) (faceSet l u i) (Icc l u):=fun p hp=>face_point_mem box i hz hp
  have fC:ContinuousOn F (Icc l u):=fun q hq=>(C.1 q hq).continuousAt.continuousWithinAt
  have P:ContinuousOn (facePoint i z) (faceSet l u i):=(face_point_cont i z).continuousOn
  have I1:IntegrableOn (fun p=>(facePoint i z p) 0*F (facePoint i z p)*grad F (facePoint i z p) i) (faceSet l u i):=
    ((((continuous_apply 0).continuousOn.comp P M).mul (fC.comp P M)).mul ((C.2 i).comp P M)).integrableOn_compact isCompact_Icc
  have I2:IntegrableOn (fun p=>2*radialDelta i*(F (facePoint i z p))^2) (faceSet l u i):=
    (((fC.comp P M).pow 2).const_mul (2*radialDelta i)).integrableOn_compact isCompact_Icc
  unfold current derivativeFace squareFace
  rw [integral_sub I1 I2,integral_const_mul]
theorem split_face_flux {F:CutW→ℝ}{l u:CutW}(box:l≤u)(C:regular (Icc l u) F):
    faceFlux F l u=derivativeFlux F l u-2*squareFace F l u 0 (u 0)+2*squareFace F l u 0 (l 0):=by
  unfold faceFlux
  change (∑i:Fin 3,((∫p in faceSet l u i,current F i (facePoint i (u i) p))-
    ∫p in faceSet l u i,current F i (facePoint i (l i) p)))=_
  simp_rw [actual_face box C _ (Or.inr rfl),actual_face box C _ (Or.inl rfl)]
  unfold derivativeFlux
  norm_num [Fin.sum_univ_three,radialDelta]
  ring
def physicalEnergy (F:CutW→ℝ)(l u:CutW):ℝ:=∫q in Icc l u,q 0*dot (grad F q) (grad F q)
theorem controlled_cut_energy {D:Set ℂ}{R:ℝ}(hD:MeasurableSet D)(bd:D⊆Metric.closedBall (0:ℂ) R)
    {bdy:ℂ→ℝ}(B:Continuous bdy){l u:ℕ→CutW}
    (box:∀n,l n≤u n)(lp:∀n,0<l n 0)
    (H:∀q:CutW,0<q 0→DifferentiableAt ℝ (cutGraph D bdy) q)
    (C:∀n,regular (Icc (l n) (u n)) (cutGraph D bdy))
    (J:∀n,∀q∈Icc (l n) (u n),∀i:Fin 3,DifferentiableAt ℝ (fun x=>grad (cutGraph D bdy) x i) q)
    (side_and_radial_flux:Tendsto (fun n=>derivativeFlux (cutGraph D bdy) (l n) (u n)) atTop (𝓝 0))
    (upper_mass:Tendsto (fun n=>squareFace (cutGraph D bdy) (l n) (u n) 0 (u n 0)) atTop (𝓝 0))
    (boundary_mass:Tendsto (fun n=>squareFace (cutGraph D bdy) (l n) (u n) 0 (l n 0)) atTop
      (𝓝 (∫p:Fin 2→ℝ,(bdy (boundaryPoint (p 0) (p 1)))^2))) :
    Tendsto (fun n=>physicalEnergy (cutGraph D bdy) (l n) (u n)) atTop
      (𝓝 (2*(∫p:Fin 2→ℝ,(bdy (boundaryPoint (p 0) (p 1)))^2))) :=by
  have A:=(side_and_radial_flux.sub (upper_mass.const_mul 2)).add (boundary_mass.const_mul 2)
  simp only [mul_zero,sub_zero,zero_add] at A
  apply A.congr
  intro n
  unfold physicalEnergy
  rw [true_box_energy hD bd B (box n) (lp n) H (C n) (J n),split_face_flux (box n) (C n)]
#print axioms actual_face
#print axioms controlled_cut_energy
end AdS5CFT4.Gauge.NullWave
