import AdS5CFT4.Gauge.KaigorodovGeodesic
/-! Actual parallel-propagated transverse tidal component along the
selected affine-null curve. This establishes a genuine non-bounded
frame curvature at finite affine parameter, without inferring it from
the Ricci scalar (which is the constant AdS value). -/
noncomputable section
namespace AdS5CFT4.Gauge.Kaigorodov
open Real Filter Set
open scoped Topology BigOperators

def screen(L z:ℝ):X:=![0,0,0,z/L,0]
def screenD(L:ℝ):X:=![0,0,0,1/L,0]
theorem screen_jet(L z:ℝ)(i:Fin 5):HasDerivAt (fun t=>screen L t i) (screenD L i) z:=by
  fin_cases i <;>simp [screen,screenD]
  all_goals first | exact hasDerivAt_const _ _ | simpa [one_div] using (hasDerivAt_id' z).div_const L

theorem actual_screen {L μ z:ℝ}(lp:0<L)(zp:0<z)(p:ℝ):
    (∑a:Fin 5,∑b:Fin 5,NullWave.metric L μ z a b*screen L z a*screen L z b)=1 ∧
    (∑a:Fin 5,∑b:Fin 5,NullWave.metric L μ z a b*screen L z a*K L μ p z b)=0:=by
  constructor <;>norm_num [NullWave.metric,NullWave.eta,NullWave.delta,K,screen,Fin.sum_univ_succ]
  field_simp [lp.ne',zp.ne']

theorem actual_parallel_screen {L μ z:ℝ}(lp:0<L)(zp:0<z)(p:ℝ)(i:Fin 5):
    K L μ p z 0*deriv (fun t=>screen L t i) z+
     ∑a:Fin 5,∑b:Fin 5,NullWave.actualConnection L μ z i a b*K L μ p z a*screen L z b=0:=by
  rw [(screen_jet L z i).deriv]
  simp_rw [NullWave.actual_connection lp zp]
  fin_cases i <;>norm_num [K,screen,screenD,speed,NullWave.coeff,NullWave.eta,NullWave.delta,Fin.sum_univ_succ]
  all_goals field_simp [lp.ne',zp.ne'] <;>ring

/-- R^i_{a i b} with the same curvature convention as actualRicci. -/
def sectionalComp(L μ z:ℝ)(i a b:Fin 5):ℝ:=
    NullWave.coordD (fun t=>NullWave.actualConnection L μ t i a b) z i-
    NullWave.coordD (fun t=>NullWave.actualConnection L μ t i a i) z b+
    ∑j:Fin 5,(NullWave.actualConnection L μ z i i j*NullWave.actualConnection L μ z j a b-
      NullWave.actualConnection L μ z i b j*NullWave.actualConnection L μ z j a i)

theorem actual_transverse_component {L μ z:ℝ}(lp:0<L)(zp:0<z)(a b:Fin 3):
    sectionalComp L μ z 3 (Fin.castLE (by decide:3≤5) a) (Fin.castLE (by decide:3≤5) b)=
      -NullWave.eta (Fin.castLE (by decide:3≤5) a) (Fin.castLE (by decide:3≤5) b)/z^2+
      μ*z^2*NullWave.delta (Fin.castLE (by decide:3≤5) a) 1*NullWave.delta (Fin.castLE (by decide:3≤5) b) 1:=by
  unfold sectionalComp
  simp_rw [NullWave.conn_partial lp zp,NullWave.actual_connection lp zp]
  fin_cases a <;>fin_cases b <;>norm_num [NullWave.coeff,NullWave.coeffD,NullWave.eta,NullWave.delta,Fin.sum_univ_succ] <;>
    field_simp [zp.ne'] <;>ring

/-- Screen-normalized R(e,k,e,k); the screen index 3 is the only
nonzero component, and the actual metric factor g33 cancels (z/L)².
All other k components vanish outside Fin 3. -/
def physicalTidal(L μ p z:ℝ):ℝ:=
    (∑a:Fin 3,∑b:Fin 3,sectionalComp L μ z 3 (Fin.castLE (by decide:3≤5) a)
      (Fin.castLE (by decide:3≤5) b)*K L μ p z (Fin.castLE (by decide:3≤5) a)*
      K L μ p z (Fin.castLE (by decide:3≤5) b))*
      NullWave.metric L μ z 3 3*(screen L z 3)^2

theorem actual_frame_tidal {L μ z:ℝ}(lp:0<L)(mp:0<μ)(zp:0<z)(p:ℝ):
    physicalTidal L μ p z=2*μ*p^2*z^6/L^4:=by
  unfold physicalTidal
  simp_rw [actual_transverse_component lp zp]
  norm_num [Fin.sum_univ_three,NullWave.metric,NullWave.eta,NullWave.delta,screen,K,speed]
  have SS:(sqrt μ)^2=μ:=sq_sqrt mp.le
  field_simp [lp.ne',zp.ne']
  rw [SS];ring

theorem finite_affine_unbounded_tidal {L μ p z0:ℝ}(lp:0<L)(mp:0<μ)(pp:0<p)(zp:0<z0):
    Tendsto (physicalTidal L μ p) atTop atTop ∧
      Tendsto (clock L μ p z0) atTop (𝓝 (clockMax L μ p z0)) ∧ 0<clockMax L μ p z0:=by
  refine ⟨?_,clock_limit L μ p z0,(finite_positive_affine_time lp mp pp zp).2.1⟩
  have Cp:0<2*μ*p^2/L^4:=by positivity
  apply tendsto_atTop.mpr
  intro a
  let M:=max 1 (|a|/(2*μ*p^2/L^4))
  have M1:1≤M:=le_max_left _ _
  have E:|a|/(2*μ*p^2/L^4)≤M:=le_max_right _ _
  filter_upwards [eventually_ge_atTop M] with z hz
  have z1:1≤z:=M1.trans hz
  have Z: z≤z^6:=by
    calc z=z*1:=by ring
         _≤z*z^5:=mul_le_mul_of_nonneg_left (one_le_pow₀ z1) (by linarith)
         _=z^6:=by ring
  rw [actual_frame_tidal lp mp (by linarith)]
  have A:|a|≤(2*μ*p^2/L^4)*z:=(div_le_iff₀ Cp).mp (E.trans hz) |>.trans_eq (by ring)
  have B:=mul_le_mul_of_nonneg_left Z Cp.le
  have C:=le_abs_self a
  calc a≤(2*μ*p^2/L^4)*z:=C.trans A
       _≤(2*μ*p^2/L^4)*z^6:=B
       _=_:=by ring

#print axioms actual_parallel_screen
#print axioms actual_frame_tidal
#print axioms finite_affine_unbounded_tidal
end AdS5CFT4.Gauge.Kaigorodov
