import AdS5CFT4.Moduli.D3ProbeQuartic

/-! First magnetic term beyond the independently matched F⁴ operator.
The classical source/flat DBI difference has a genuine sixth-order
term. A piece of string-scale dimension vanishes in α′→0, and a
separate finite backreaction term, proportional to g_s N², remains. -/
noncomputable section
namespace AdS5CFT4.Moduli.Probe4
open Real Filter Set
open scoped Topology

theorem mag_sextic {h:ℝ} (hh:0<h) (T k:ℝ) :
    Tendsto (fun B:ℝ↦(magLag T h (k*B)+T*(k*B)^2/2-T*h*(k*B)^4/8)/B^6)
      (𝓝[≠] 0) (𝓝 (-T*h^2*k^6/16)) := by
  let g := fun B:ℝ↦-T*h^2*k^6*(sqrt (1+h*(k*B)^2)+3)/(8*(1+sqrt (1+h*(k*B)^2))^3)
  have cg : ContinuousAt g 0 := by unfold g; fun_prop (disch:=positivity)
  have g0 : g 0= -T*h^2*k^6/16 := by simp [g]; ring
  rw [←g0]; apply cg.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with B hb
  have nz : B≠0 := hb
  let w:=sqrt (1+h*(k*B)^2)
  have wp : 0≤w := sqrt_nonneg _
  have hs : w^2=1+h*(k*B)^2 := sq_sqrt (by positivity)
  have den : 1+w≠0 := by positivity
  have q : 1-w+h*(k*B)^2/2-(h*(k*B)^2)^2/8 =
       -(h*(k*B)^2)^3*(w+3)/(8*(1+w)^3) := by
    rw [show h*(k*B)^2=w^2-1 by linarith]; field_simp [den] <;> ring
  rw [(lagrangians hh T _).1]
  change -T*h^2*k^6*(w+3)/(8*(1+w)^3)= (T/h*(1-w)+T*(k*B)^2/2-T*h*(k*B)^4/8)/B^6
  rw [show T/h*(1-w)+T*(k*B)^2/2-T*h*(k*B)^4/8=T/h*(1-w+h*(k*B)^2/2-(h*(k*B)^2)^2/8) by field_simp <;> ring,q]
  field_simp [den,nz] <;> ring

def magInteraction6 (T h k B:ℝ) :=
  (magLag T h (k*B)-magLag T 1 (k*B)-T*(h-1)*k^4*B^4/8)/B^6

theorem flat_subtracted_sextic {h:ℝ} (hh:0<h) (T k:ℝ) :
    Tendsto (magInteraction6 T h k) (𝓝[≠] 0) (𝓝 (-T*(h^2-1)*k^6/16)) := by
  have e:=(mag_sextic hh T k).sub (mag_sextic (by norm_num:0<(1:ℝ)) T k)
  convert e using 1
  · funext B; unfold magInteraction6; ring
  · ring

def committed6 (gs α M:ℝ) (N:ℕ) :=
  -(N:ℝ)*α^2/(4*M^4)-gs*(N:ℝ)^2/(32*π^3*M^8)

theorem source_sextic {gs α C M r:ℝ} (hg:0<gs) (hα:0<α) (hM:0<M) (hr:0<r)
    (N:ℕ) (flux:magneticFiveFlux gs 1 C r=(2*π)^4*α^2*N) :
    let c4:=(N:ℝ)/(16*π^2*M^4)
    Tendsto (fun B↦(magneticDifference gs α C M B-c4*B^4)/B^6)
      (𝓝[≠] 0) (𝓝 (committed6 gs α M N)) := by
  dsimp only
  have q:=(quantized_flux_iff_charge hg hr 1 C N).mp flux
  let h:=1+C/(2*π*α*M)^4
  have hh:0<h := by unfold h; rw [q]; positivity
  have c : tension3 gs α*(h-1)*(2*π*α)^4/8=(N:ℝ)/(16*π^2*M^4) := by
    unfold h tension3; rw [q]; field_simp; ring
  have d : -(tension3 gs α)*(h^2-1)*(2*π*α)^6/16=committed6 gs α M N := by
    unfold h tension3 committed6; rw [q]; field_simp; ring
  have e:=flat_subtracted_sextic hh (tension3 gs α) (2*π*α)
  rw [d] at e
  apply e.congr; intro B
  unfold magInteraction6 magneticDifference
  rw [←c]; ring

theorem decoupled_sextic (N:ℕ) (gs M:ℝ) :
    Tendsto (fun α↦committed6 gs α M N) (𝓝[>] 0) (𝓝 (-gs*(N:ℝ)^2/(32*π^3*M^8))) := by
  have e : Continuous (fun α↦committed6 gs α M N) := by unfold committed6; fun_prop
  simpa [committed6,neg_div] using (e.continuousAt (x:=0)).continuousWithinAt.tendsto (s:=Ioi 0)

#print axioms source_sextic
#print axioms decoupled_sextic
end AdS5CFT4.Moduli.Probe4
