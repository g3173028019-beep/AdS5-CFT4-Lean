import AdS5CFT4.Moduli.LLMFluxRingFields
import AdS5CFT4.Moduli.LLMCausalTime
/-! Original LLM radial-time metric on a path at fixed Cartesian
plane position and fixed round-three-sphere coordinates. No null
geodesic completeness or global fastest-path assertion is needed.
For a radial source the axis filling determines the optical delay. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Optical
open Real Set Metric Finset MeasureTheory Filter
open scoped BigOperators Interval Topology Matrix

def lightRate (y P:ℝ):ℝ:=sqrt (P*(1-P))/y

theorem actual_optical_rate {y P:ℝ}(yp:0<y)(Pp:0<P)(Pl:P<1):
    (hInv y (1/2-P))⁻¹=lightRate y P:=by
  have p:0<P*(1-P):=mul_pos Pp (sub_pos.mpr Pl)
  unfold hInv lightRate
  rw [show 1-4*(1/2-P)^2=4*(P*(1-P)) by ring,sqrt_mul (by norm_num:0≤(4:ℝ))]
  norm_num
  field_simp [(sqrt_pos.2 p).ne',yp.ne']

theorem physical_radial_null {y P:ℝ}(yp:0<y)(Pp:0<P)(Pl:P<1)(X Y:ℝ):
    0<lightRate y P ∧
      (![lightRate y P,0,0,1]:Fin 4→ℝ) ⬝ᵥ
        (Causal.cartMetric (hInv y (1/2-P)) X Y *ᵥ ![lightRate y P,0,0,1])=0:=by
  have p:0<P*(1-P):=mul_pos Pp (sub_pos.mpr Pl)
  refine ⟨div_pos (sqrt_pos.2 p) yp,?_⟩
  rw [Causal.actual_cart_norm,←actual_optical_rate yp Pp Pl]
  unfold Causal.shifted
  have A:0<hInv y (1/2-P):=by
    unfold hInv
    have s:0<1-4*(1/2-P)^2:=by nlinarith [p]
    positivity
  simp only [mul_zero,add_zero,zero_pow (by decide:2≠0),zero_add,one_pow]
  field_simp [A.ne'] <;>ring

def cap (s y:ℝ):ℝ:=s/(s+y^2)

theorem axis_disc {s y:ℝ}(sp:0≤s)(yp:0<y):
    filling (ball (0:ℂ) (sqrt s)) 0 y=cap s y:=by
  have C:=(disk_convolution (sqrt_nonneg s) (r:=0) (by norm_num) yp).1
  have E:disc (sqrt s) 0 y=s+y^2:=by
    unfold disc B
    norm_num [sq_sqrt sp]
    rw [show (y^2-s)^2+4*y^2*s=(s+y^2)^2 by ring,sqrt_sq (by positivity)]
  simp only [zfield,Complex.ofReal_zero,diskZ,E,B,zero_pow (by decide:2≠0),zero_add,sq_sqrt sp] at C
  unfold cap
  have dp:0<s+y^2:=by positivity
  field_simp [dp.ne'] at C ⊢
  linarith

theorem axis_ring {a b y:ℝ}(ap:0≤a)(ab:a≤b)(yp:0<y):
    filling (annulus (sqrt a) (sqrt b)) 0 y=cap b y-cap a y:=by
  have bp:=ap.trans ab
  have sub:ball (0:ℂ) (sqrt a)⊆ball 0 (sqrt b):=ball_subset_ball (sqrt_le_sqrt ab)
  rw [filling_original (annulus_meas _ _),Flux.annulus_difference]
  have ki:=((K_int yp).comp_sub_left (0:ℂ)).integrableOn (s:=ball (0:ℂ) (sqrt b))
  rw [setIntegral_sdiff measurableSet_ball ki sub,←filling_original measurableSet_ball,
      ←filling_original measurableSet_ball,axis_disc bp yp,axis_disc ap yp]

def sharpCell (N j:ℕ):Set ℂ:=annulus (sqrt ((2*(j:ℝ))/(N:ℝ)))
    (sqrt ((2*(j:ℝ)+1)/(N:ℝ)))
def sharpDroplet (N:ℕ):Set ℂ:=⋃j∈Finset.range N,sharpCell N j

def increment (N k:ℕ)(y:ℝ):ℝ:=cap (((k:ℝ)+1)/(N:ℝ)) y-cap ((k:ℝ)/(N:ℝ)) y

def blackFill (N:ℕ)(y:ℝ):ℝ:=∑j∈Finset.range N,increment N (2*j) y
def whiteFill (N:ℕ)(y:ℝ):ℝ:=∑j∈Finset.range N,increment N (2*j+1) y

theorem actual_cells_disjoint {N:ℕ}(Np:0<N):
    ((Finset.range N:Set ℕ)).PairwiseDisjoint (sharpCell N):=by
  have np:0<(N:ℝ):=by exact_mod_cast Np
  intro i hi j hj ne
  apply Set.disjoint_left.mpr
  intro p pi pj
  rcases lt_or_gt_of_ne ne with lt|gt
  · have E:(2*(i:ℝ)+1)/(N:ℝ)≤2*(j:ℝ)/(N:ℝ):=by
      apply div_le_div_of_nonneg_right _ np.le
      have J:(i:ℝ)+1≤(j:ℝ):=by exact_mod_cast lt
      linarith
    exact (not_le_of_gt pi.2) ((sqrt_le_sqrt E).trans pj.1)
  · have E:(2*(j:ℝ)+1)/(N:ℝ)≤2*(i:ℝ)/(N:ℝ):=by
      apply div_le_div_of_nonneg_right _ np.le
      have J:(j:ℝ)+1≤(i:ℝ):=by exact_mod_cast gt
      linarith
    exact (not_le_of_gt pj.2) ((sqrt_le_sqrt E).trans pi.1)

theorem sharp_meas (N:ℕ):MeasurableSet (sharpDroplet N):=
  (Finset.range N).measurableSet_biUnion (fun _ _=>annulus_meas _ _)

theorem actual_sharp_axis {N:ℕ}(Np:0<N){y:ℝ}(yp:0<y):
    filling (sharpDroplet N) 0 y=blackFill N y:=by
  rw [filling_original (sharp_meas N),sharpDroplet,
      integral_biUnion_finset (s:=sharpCell N) (Finset.range N) (fun _ _=>annulus_meas _ _)
        (actual_cells_disjoint Np) (fun _ _=>((K_int yp).comp_sub_left (0:ℂ)).integrableOn)]
  unfold blackFill
  apply sum_congr rfl
  intro j _
  have np:0<(N:ℝ):=by exact_mod_cast Np
  rw [sharpCell,←filling_original (annulus_meas _ _),axis_ring (by positivity) (by gcongr <;>linarith) yp]
  simp [increment] <;>ring

#print axioms physical_radial_null
#print axioms axis_disc
#print axioms actual_sharp_axis
end AdS5CFT4.Moduli.LLM.Optical
