import AdS5CFT4.Protected.AllBridgeCenteredMeasure

/-! The incoming charge-two exception to the all-bridge
multiparticle Gram identity. The original two-derivative product
rule shows exactly which disconnected Gram terms must be removed,
rather than treating T₂ as a higher-charge Laplacian-ground SPO.
In particular the p≥3 case reproduces the separate subtraction
in Aprile et al. arXiv:2007.09395 Eq. (123). -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (tr lap centerDeriv)
open AdS5CFT4.Protected.SingleParticle (traceGradient gradient_two_traces lap_trace_one projectedSingle projected_lap_ground projected_center_ground)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL)
open scoped Classical ComplexConjugate
variable {N:ℕ}

lemma ordered_cross_one(F G:P N):orderedCross 1 F G=traceGradient F G:=by
 rw [show (1:ℕ)=0+1 by rfl,ordered_cross_succ]
 unfold traceGradient
 simp only [ordered_cross_zero,Fintype.sum_prod_type,swapEdge]
 rw [sum_comm]

lemma lap_product_connected(F G:P N):
 lap (F*G)=lap F*G+C (2:ℂ)*orderedCross 1 F G+F*lap G:=by
 rw [lap_product,ordered_cross_one,traceGradient,show (C (2:ℂ):P N)=2 by exact map_ofNat C 2]

theorem first_bridge_disconnected_raw(S F G:P N):
 multiJoinedWick 1 S F G=
 (Gaussian.inner (S*F) (tr N 2*G)-Gaussian.inner (lap S*F) G-Gaussian.inner (S*lap F) G)/2:=by
 rw [actual_ordered_gaussian_join,Nat.factorial_one,Nat.cast_one,div_one]
 have H:=iter_lap_measured_right 1 (S*F) G
 rw [pow_one,iterLap,iterLap,lap_product_connected,
  AdS5CFT4.Perturbative.BargmannTransport.inner_add_left,AdS5CFT4.Perturbative.BargmannTransport.inner_add_left,
  inner_scalarL,show conj (2:ℂ)=2 by exact map_ofNat (starRingEnd ℂ) 2] at H
 rw [H]
 ring

theorem first_bridge_disconnected_center(S F G:P N)(cs:centerDeriv S=0)(cf:centerDeriv F=0)(cg:centerDeriv G=0):
 multiJoinedWick 1 S F G=
 (Gaussian.inner (S*F) (tTrace N 2*G)-Gaussian.inner (lap S*F) G-Gaussian.inner (S*lap F) G)/2:=by
 rw [first_bridge_disconnected_raw]
 have E:Gaussian.inner (S*F) (tr N 2*G)=Gaussian.inner (S*F) (tTrace N 2*G):=by
  calc
   _=Gaussian.inner (Traceless.project N (S*F)) (tr N 2*G):=by rw [map_mul,center_ground_fixed S cs,center_ground_fixed F cf]
   _=Gaussian.inner (S*F) (Traceless.project N (tr N 2*G)):=centered_self_adjoint _ _ _
   _=_:=by rw [map_mul,center_ground_fixed G cg];rfl
 rw [E]

lemma measured_lap_trace2_center(hN:0<N):lap (tTrace N 2)=C (2*((N:ℂ)^2-1)):=by
 have E:lap (tr N 1^2)=C (2*(N:ℂ)):=by
  rw [pow_two,lap_product,lap_trace_one N,zero_mul,mul_zero,zero_add,add_zero]
  change 2*traceGradient (tr N 1) (tr N 1)=_
  rw [gradient_two_traces 1 1 (by decide) (by decide)]
  norm_num [AdS5CFT4.Protected.GiantHHL.Color.zeroTrace]
  exact Or.inl rfl
 rw [t2 hN,lap_sub,lap_scale,lap_trace2,E,←map_mul,←map_sub]
 congr 1
 field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne']

theorem charge_two_first_bridge_subtraction(p:ℕ)(hp:3≤p)(hN:p≤N)(G:P N)(cg:centerDeriv G=0):
 multiJoinedWick 1 (tTrace N 2) (projectedSingle N p) G=
 (Gaussian.inner (tTrace N 2*projectedSingle N p) (tTrace N 2*G)-
   2*((N:ℂ)^2-1)*Gaussian.inner (projectedSingle N p) G)/2:=by
 have C0:centerDeriv (tTrace N 2)=0:=center_project_ground (tr N 2)
 rw [first_bridge_disconnected_center (tTrace N 2) (projectedSingle N p) G C0 (projected_center_ground hN (by omega)) cg,
  projected_lap_ground hN hp,mul_zero,measured_lap_trace2_center (by omega),
  inner_scalarL]
 have Z:Gaussian.inner (0:P N) G=0:=by simp [Gaussian.inner_coeff]
 simp only [Z,sub_zero,map_mul,map_sub,map_pow,map_ofNat,map_natCast,map_one]

theorem both_charge_two_subtraction(hN:0<N)(G:P N)(cg:centerDeriv G=0):
 multiJoinedWick 1 (tTrace N 2) (tTrace N 2) G=
 (Gaussian.inner (tTrace N 2*tTrace N 2) (tTrace N 2*G)-
   4*((N:ℂ)^2-1)*Gaussian.inner (tTrace N 2) G)/2:=by
 have C0:centerDeriv (tTrace N 2)=0:=center_project_ground (tr N 2)
 rw [first_bridge_disconnected_center (tTrace N 2) (tTrace N 2) G C0 C0 cg,measured_lap_trace2_center hN]
 have D1:Gaussian.inner (C (2*((N:ℂ)^2-1))*tTrace N 2) G=
    2*((N:ℂ)^2-1)*Gaussian.inner (tTrace N 2) G:=by
  rw [inner_scalarL];simp only [map_mul,map_sub,map_pow,map_ofNat,map_natCast,map_one]
 have D2:Gaussian.inner (tTrace N 2*C (2*((N:ℂ)^2-1))) G=
    2*((N:ℂ)^2-1)*Gaussian.inner (tTrace N 2) G:=by
  rw [mul_comm (tTrace N 2),D1]
 rw [D1,D2]
 ring

#print axioms first_bridge_disconnected_center
#print axioms measured_lap_trace2_center
#print axioms charge_two_first_bridge_subtraction
#print axioms both_charge_two_subtraction
end AdS5CFT4.Protected.OneBridge
