import AdS5CFT4.Gauge.SphericalBoltTangent
/-! Genuine real Euclidean Einstein residual of the entire spherical
parameter family. Reuse the previously derived original static
Christoffel and diagonal Ricci; explicitly check every original
off-diagonal contraction. The fixed-angle/radial bolt chart pullback
is tensorial, hence its directional linearized residual is zero.
At the smooth bolt the extension follows by continuity of the
local Ricci jet (standard geometry, explicit continuity datum below).
No TT Lichnerowicz eigenbasis is presumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphericalBolt
open Real Filter Set
open AdS5CFT4.Moduli.Black
open AdS5CFT4.Moduli.Black.Ix
open AdS5CFT4.Moduli.Global (F mass FD eDiag staticGamma staticSym staticTrace staticRicDiag
  euclidean_symbols euclidean_Ricci_Einstein dF bracketCoeff angular)
open scoped Topology
def fullRic(f:ℝ→ℝ)(u:ℝ)(a b:Ix):ℝ:=
  deriv (fun t=>staticGamma f t r b a) u-
  (if b=r then deriv (fun t=>staticTrace f t a) u else 0)+
  sum5 (fun k=>sum5 (fun l=>
    staticGamma f u k k l*staticGamma f u l b a-
    staticGamma f u k b l*staticGamma f u l k a-
    bracketCoeff l k b*staticGamma f u k l a))
theorem off_radial_sym(u f d:ℝ){a b:Ix}(N:a≠b):staticSym u f d r b a=0:=by
  cases a <;>cases b <;> simp_all [staticSym]
  all_goals intro E;exact (N E.symm).elim
theorem off_trace_sym(u f d:ℝ){a:Ix}(N:a≠r):
    sum5 (fun k=>staticSym u f d k k a)=0:=by
  cases a with
  | v => simp [staticSym,sum5]
  | r => contradiction
  | x i => fin_cases i <;>norm_num [staticSym,sum5,Fin.sum_univ_three,AdS4CFT3.OneLoop.Frame.eps]
theorem actual_offdiag {f d:ℝ→ℝ}{u:ℝ}(up:0<u)(fp:0<f u)
    (J:∀t>0,HasDerivAt f (d t) t){a b:Ix}(N:a≠b):
    fullRic f u a b=0:=by
  have near:∀ᶠ t in 𝓝 u,0<t∧0<f t:=
    (eventually_gt_nhds up).and ((J u up).continuousAt (Ioi_mem_nhds fp))
  have L:(fun t=>staticGamma f t r b a)=ᶠ[𝓝 u](fun _=>0):=by
    filter_upwards [near] with t ht
    rw [euclidean_symbols ht.1 (J t ht.1) ht.2]
    exact off_radial_sym _ _ _ N
  have P: (if b=r then deriv (fun t=>staticTrace f t a) u else 0)=0:=by
    split_ifs with B
    case pos =>
      have A:a≠r:=by simpa [B] using N
      have E:(fun t=>staticTrace f t a)=ᶠ[𝓝 u](fun _=>0):=by
        filter_upwards [near] with t ht
        unfold staticTrace
        simp_rw [euclidean_symbols ht.1 (J t ht.1) ht.2]
        exact off_trace_sym _ _ _ A
      rw [E.deriv_eq];simp
    case neg =>rfl
  unfold fullRic
  rw [L.deriv_eq,P]
  simp only [deriv_const,sub_zero,zero_add,euclidean_symbols up (J u up) fp]
  rcases a with (_|_|i) <;>rcases b with (_|_|j) <;>simp_all [sum5,Fin.sum_univ_three,staticSym,bracketCoeff,angular]
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals norm_num [AdS4CFT3.OneLoop.Frame.eps] at *
  all_goals field_simp [fp.ne',up.ne'] <;>ring
def originalResidual (L h u:ℝ)(a b:Ix):ℝ:=
  fullRic (F L (mass L h)) u a b+
    (if a=b then 4/L^2*eDiag (F L (mass L h)) u a else 0)
theorem actual_all_Euclidean_Einstein {L h ρ:ℝ}(lp:0<L)(hp:0<h)(rp:0<ρ)(a b:Ix):
    originalResidual L h (radius h (ρ^2)) a b=0:=by
  have U:=r_pos hp (sq_nonneg ρ)
  have P:0<F L (mass L h) (radius h (ρ^2)):=by
    rw [actual_f lp hp (sq_nonneg ρ)]
    have := d_pos lp h
    positivity
  unfold originalResidual
  by_cases N:a=b
  · subst b
    simp only [if_pos rfl]
    change staticRicDiag (F L (mass L h)) (radius h (ρ^2)) a+_ =0
    rw [euclidean_Ricci_Einstein lp U P]
    simp
    ring
  · rw [actual_offdiag U P (fun _ ht=>dF L (mass L h) ht) N]
    simp [N]
def polarScale(L h ρ:ℝ):Ix→ℝ
  | v=>1/kappa L h
  | r=>ρ/radius h (ρ^2)
  | x _=>1
def polarResidual(L h ρ:ℝ)(a b:Ix):ℝ:=
   polarScale L h ρ a*polarScale L h ρ b*originalResidual L h (radius h (ρ^2)) a b
theorem actual_bolt_tangent_Einstein {L h ρ:ℝ}(lp:0<L)(hp:0<h)(rp:0<ρ)(a b:Ix):
    HasDerivAt (fun t=>polarResidual L t ρ a b) 0 h:=by
  have E:(fun t=>polarResidual L t ρ a b)=ᶠ[𝓝 h](fun _=>0):=by
    filter_upwards [eventually_gt_nhds hp] with t ht
    unfold polarResidual
    rw [actual_all_Euclidean_Einstein lp ht rp,mul_zero]
  exact (hasDerivAt_const h (0:ℝ)).congr_of_eventuallyEq E
theorem continuous_bolt_residual {R:ℝ→ℝ}(C0:ContinuousAt R 0)
    (E:∀ρ>0,R ρ=0):R 0=0:=by
  have A:=C0.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have B:Tendsto R (𝓝[>] (0:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact (E ρ hρ).symm
  exact tendsto_nhds_unique A B
#print axioms actual_offdiag
#print axioms actual_all_Euclidean_Einstein
#print axioms actual_bolt_tangent_Einstein
end AdS5CFT4.Gauge.SphericalBolt
