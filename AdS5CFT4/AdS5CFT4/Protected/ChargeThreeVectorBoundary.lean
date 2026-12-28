import AdS5CFT4.Protected.ChargeThreeVectorEquation

/-! The original canonical boundary flux of the new 33 vector solution.
Keeping the full field strength, including the radial derivative of
its multiplicative factor, fixes the separated weight-three/current
three-point coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.VectorExchange.Three
open Real Filter
open scoped Topology

def flux33(z:ℝ)(x a b:E4)(j:Fin 4):ℝ:=exterior (A (coord 0 a) (coord 0 b)) (coord z x) 0 j.succ/z^3

theorem true_flux {z:ℝ}(hz:0<z)(x a b:E4)(j:Fin 4):
 flux33 z x a b j=fieldFactor (coord 0 a) (coord 0 b) (coord z x)*flux z x a b j:=by
 unfold flux33 flux;rw [actual_exterior hz (coord0 0 a) (coord0 0 b),field_strength hz (coord0 0 a) (coord0 0 b)]
 unfold F;ring

lemma pair_zero{x a b:E4}(ha:x≠a)(hb:x≠b):Tendsto (fun z:ℝ=>u (coord 0 a) (coord 0 b) (coord z x)) (𝓝[>] 0) (𝓝 0):=by
 have A:=dist_pos.mpr ha;have B:=dist_pos.mpr hb
 simp only [u,K,qcoord,coord0,sub_zero]
 have H:ContinuousAt (fun z:ℝ=>z/(z^2+dist x a^2)*(z/(z^2+dist x b^2))) 0:=by fun_prop (disch:=first | positivity | norm_num)
 have T:Tendsto _ (𝓝[>] (0:ℝ)) _:=H.tendsto.mono_left nhdsWithin_le_nhds
 simpa using T

theorem boundary_current33{x a b:E4}(ha:x≠a)(hb:x≠b)(ab:a≠b)(j:Fin 4):
 Tendsto (fun z:ℝ=>flux33 z x a b j) (𝓝[>] 0) (𝓝 (Bdry3 x a b j/(2*dist a b^2))) :=by
 have H:=pair_zero ha hb
 have D:Tendsto (fun z:ℝ=>fieldFactor (coord 0 a) (coord 0 b) (coord z x)) (𝓝[>] 0) (𝓝 (1/(2*dist a b^2))) :=by
  unfold fieldFactor;rw [qcoord];norm_num;simpa using (tendsto_const_nhds.add H : Tendsto (fun z:ℝ=>1/(2*dist a b^2)+u (coord 0 a) (coord 0 b) (coord z x)) _ _)
 have T:=D.mul (boundary_current ha hb ab j)
 have E:(fun z:ℝ=>fieldFactor (coord 0 a) (coord 0 b) (coord z x)*flux z x a b j)=ᶠ[𝓝[>]0] fun z=>flux33 z x a b j:=by
  filter_upwards [self_mem_nhdsWithin] with z hz using (true_flux hz x a b j).symm
 simpa [div_eq_mul_inv,mul_comm] using T.congr' E

#print axioms true_flux
#print axioms boundary_current33
end AdS5CFT4.Protected.Witten.VectorExchange.Three
