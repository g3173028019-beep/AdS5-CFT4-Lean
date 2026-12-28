import AdS5CFT4.Gauge.STUTensorKomar
import Mathlib.Analysis.Calculus.Deriv.Shift
/-! Actual spacetime derivative of the charged homogeneous tensor
metric in its regular ingoing chart. The generic connection identity
is specialized to literal coordinate lines of the time/radial field.
The input is ordinary second differentiability of the *actual*
connection, not a wave/response equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUTensor
open Real Filter Set Matrix
open scoped Topology BigOperators
open AdS5CFT4.Gauge.VectorKomar
open AdS5CFT4.Gauge.IIBLinear (EntryJet)

def point(F C X:ℝ→ℝ)(H:ℝ→ℝ→ℝ)(t r:ℝ):Jet where
  f:=F r;c:=C r;x:=X r;H:=H t r
  df:=deriv F r;dc:=deriv C r;dx:=deriv X r
  Hv:=deriv (fun t=>H t r) t;Hr:=deriv (H t) r
def line(F C X:ℝ→ℝ)(H:ℝ→ℝ→ℝ)(t r:ℝ)(a:I)(s:ℝ):Jet:=
  if a=0 then point F C X H (t+s) r else if a=1 then point F C X H t (r+s) else point F C X H t r

def secondConn(F C X:ℝ→ℝ)(H:ℝ→ℝ→ℝ)(t r:ℝ)(a:I)(i j k:I):ℝ:=
   deriv (fun s=>conn (line F C X H t r a s) i j k) 0

theorem line_base(F C X:ℝ→ℝ)(H:ℝ→ℝ→ℝ)(t r:ℝ)(a:I):
    line F C X H t r a 0=point F C X H t r:=by unfold line;split_ifs <;>simp

theorem original_flux_identity {F C X:ℝ→ℝ}{H:ℝ→ℝ→ℝ}{t r:ℝ}
    (cp:0<C r)(xp:0<X r)
    (f:DifferentiableAt ℝ F r)(c:DifferentiableAt ℝ C r)(x:DifferentiableAt ℝ X r)
    (h0:DifferentiableAt ℝ (fun s=>H s r) t)(h1:DifferentiableAt ℝ (H t) r)
    (hc:∀a i j k,DifferentiableAt ℝ (fun s=>conn (line F C X H t r a s) i j k) 0):
    let d:=point F C X H t r
    deriv (fun s=>X r*sqrt (X r)*deriv (H s) r) t+
      deriv (fun y=>X y*sqrt (X y)*(deriv (fun s=>H s y) t+F y/C y*deriv (H t) y)) r=
        -2*dens d*(∑j:I,inv d 3 j*ricci (conn d) (secondConn F C X H t r) 2 j):=by
  intro d
  let G:=line F C X H t r
  let D:=secondConn F C X H t r
  have B:∀a,G a 0=d:=line_base F C X H t r
  have N0:∀ᶠ y in 𝓝 r,0<C y ∧ 0<X y:=
    (c.continuousAt.eventually (eventually_gt_nhds cp)).and (x.continuousAt.eventually (eventually_gt_nhds xp))
  have N:∀a,∀ᶠ z in 𝓝 (0:ℝ),0<(G a z).c ∧ 0<(G a z).x:=by
    intro a
    by_cases h:a=0
    · simp [G,line,h,point,cp,xp]
    by_cases j:a=1
    · have T:Tendsto (fun z:ℝ=>r+z) (𝓝 0) (𝓝 r):=by simpa using (tendsto_id (x:=𝓝 (0:ℝ))).const_add r
      simpa [G,line,h,j,point] using T.eventually N0
    · simp [G,line,h,j,point,cp,xp]
  have T0:HasDerivAt (fun s:ℝ=>t+s) 1 0:=by simpa using (hasDerivAt_id' (0:ℝ)).const_add t
  have T1:HasDerivAt (fun s:ℝ=>r+s) 1 0:=by simpa using (hasDerivAt_id' (0:ℝ)).const_add r
  have Gjet:∀a,EntryJet (fun s=>gmat (G a s)) (firstJet d a) 0:=by
    intro a i j
    by_cases a0:a=0
    · subst a
      have P:HasDerivAt (fun s=>metric d.f d.c d.x (H s r) i j) (firstJet d 0 i j) t:=
        measured_vjet d (A:=fun s=>H s r) (t:=t) rfl h0.hasDerivAt i j
      simpa [G,line,point,gmat,d,Function.comp_def] using (HasDerivAt.comp_of_eq 0 P T0 (by simp))
    by_cases a1:a=1
    · subst a
      have P:=measured_rjet d rfl rfl rfl rfl f.hasDerivAt c.hasDerivAt x.hasDerivAt h1.hasDerivAt i j
      simpa [G,line,point,gmat,d,Function.comp_def] using (HasDerivAt.comp_of_eq 0 P T1 (by simp))
    · simpa [G,line,a0,a1,firstJet] using hasDerivAt_const (0:ℝ) (gmat d i j)
  have Vjet:∀a,HasDerivAt (fun s=>dens (G a s)) (dens d*tr (conn d) a) 0:=by
    intro a
    have trc:=actual_conn_trace d cp xp a
    rw [trc]
    by_cases a0:a=0
    · subst a;simpa [G,line,point,dens,volume] using hasDerivAt_const (0:ℝ) (volume (C r) (X r))
    by_cases a1:a=1
    · subst a
      have P:=((c.hasDerivAt.mul x.hasDerivAt).mul (x.hasDerivAt.sqrt xp.ne'))
      have Q:HasDerivAt (fun y=>volume (C y) (X y)) (dens d*(d.dc/d.c+3*d.dx/(2*d.x))) r:=by
        convert P using 1
        · rfl
        · unfold dens volume d point
          have S:(sqrt (X r))^2=X r:=sq_sqrt xp.le
          simp only [Pi.mul_apply]
          field_simp [cp.ne',xp.ne',(sqrt_pos.mpr xp).ne']
          ring_nf;rw [S];ring
      simpa [G,line,point,dens,Function.comp_def] using (HasDerivAt.comp_of_eq 0 Q T1 (by simp))
    · simpa [G,line,a0,a1,point,dens] using hasDerivAt_const (0:ℝ) (volume (C r) (X r))
  rw [←original_density_divergence cp xp G D B N Gjet
    (fun a i j k=>(hc a i j k).hasDerivAt) Vjet]
  have E(a:I):(fun s=>kRows (G a s) a)=ᶠ[𝓝 (0:ℝ)]fun s=>
      if a=0 then X r*sqrt (X r)*deriv (H (t+s)) r
      else if a=1 then X (r+s)*sqrt (X (r+s))*
         (deriv (fun u=>H u (r+s)) t+F (r+s)/C (r+s)*deriv (H t) (r+s)) else 0:=by
    filter_upwards [N a] with s hs
    rw [actual_current_table _ hs.1 hs.2]
    unfold G line point
    by_cases i:a=0 <;>by_cases j:a=1 <;>simp_all
  simp_rw [(E _).deriv_eq]
  norm_num [Fin.sum_univ_succ]
  -- Derivative under translation is exactly the usual derivative at t or r.
  rw [deriv_comp_const_add (fun x=>deriv (H x) r) t 0,
    deriv_comp_const_add (fun y=>X y*sqrt (X y)*(deriv (fun s=>H s y) t+F y/C y*deriv (H t) y)) r 0]
  simp
#print axioms original_flux_identity
end AdS5CFT4.Gauge.STUTensor
