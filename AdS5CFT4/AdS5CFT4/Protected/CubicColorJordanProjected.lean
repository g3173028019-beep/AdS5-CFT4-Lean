import AdS5CFT4.Protected.CubicColorJordanCenter

/-! Exact SU(N) compressed color traces. Removing the singlet oscillator
changes the pair and triangle differently, giving N²−4 and N²−12.
These factors come from the original finite-dimensional operator trace,
not from large-N or a list of previously tabulated d-symbols. -/
noncomputable section
namespace AdS5CFT4.Protected.CubicColor
open Matrix Finset
variable {N:ℕ}

lemma reduce_two(hN:N≠0)(A B:E N):
 trace ((traceless N*A*traceless N)*(traceless N*B*traceless N))=
 trace (traceless N*A*traceless N*B):=by
 let P:=traceless N
 have hp:P*P=P:=trace_projector_idem hN
 change trace ((P*A*P)*(P*B*P))=_
 have E:(P*A*P)*(P*B*P)=(P*A)*(P*P)*B*P:=by noncomm_ring
 rw [E,hp,trace_mul_comm _ P]
 have H:P*(P*A*P*B)=(P*P)*A*P*B:=by noncomm_ring
 rw [H,hp]

lemma reduce_three(hN:N≠0)(A B C:E N):
 trace ((traceless N*A*traceless N)*(traceless N*B*traceless N)*(traceless N*C*traceless N))=
 trace (traceless N*A*traceless N*B*traceless N*C):=by
 let P:=traceless N
 have hp:P*P=P:=trace_projector_idem hN
 change trace ((P*A*P)*(P*B*P)*(P*C*P))=_
 have E:(P*A*P)*(P*B*P)*(P*C*P)=(P*A)*(P*P)*B*(P*P)*C*P:=by noncomm_ring
 rw [E,hp,trace_mul_comm _ P]
 have H:P*(P*A*P*B*P*C)=(P*P)*A*P*B*P*C:=by noncomm_ring
 rw [H,hp]

theorem projected_trace_two(hN:N≠0)(A B:M N)(hA:trace A=0)(hB:trace B=0):
 trace (projected A*projected B)=(((N:ℂ)^2-4)/(2*N))*trace (A*B):=by
 rw [projected,projected,reduce_two hN]
 let Q:=center N
 let U:=Jordan A
 let V:=Jordan B
 change trace ((1-Q)*U*(1-Q)*V)=_
 have E:(1-Q)*U*(1-Q)*V=U*V-Q*U*V-U*Q*V+Q*U*Q*V:=by noncomm_ring
 rw [E,show Q*U*Q=0 from center_jordan_center A hA]
 simp only [zero_mul,add_zero,trace_sub]
 have HA:trace (Q*U*V)=(N:ℂ)⁻¹*trace (A*B):=by
  rw [Matrix.mul_assoc];exact center_trace_two _ _
 have HB:trace (U*Q*V)=(N:ℂ)⁻¹*trace (A*B):=by
  rw [Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,center_trace_two,trace_mul_comm B A]
 rw [HA,HB,jordan_trace_two A B hA hB]
 have hn:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr hN
 field_simp;ring

theorem projected_trace_three(hN:N≠0)(A B C:M N)(hA:trace A=0)(hB:trace B=0)(hC:trace C=0):
 trace (projected A*projected B*projected C)=(((N:ℂ)^2-12)/(4*N))*cubic A B C:=by
 rw [projected,projected,projected,reduce_three hN]
 let Q:=center N
 let U:=Jordan A
 let V:=Jordan B
 let W:=Jordan C
 change trace ((1-Q)*U*(1-Q)*V*(1-Q)*W)=_
 have E:(1-Q)*U*(1-Q)*V*(1-Q)*W=U*V*W-Q*U*V*W-U*Q*V*W-U*V*Q*W+
  Q*U*Q*V*W+Q*U*V*Q*W+U*Q*V*Q*W-Q*U*Q*V*Q*W:=by noncomm_ring
 rw [E,show Q*U*Q=0 from center_jordan_center A hA]
 have Z:U*Q*V*Q*W=0:=by
  have L:U*Q*V*Q*W=U*(Q*V*Q)*W:=by noncomm_ring
  rw [L,show Q*V*Q=0 from center_jordan_center B hB,mul_zero,zero_mul]
 rw [Z]
 simp only [zero_mul,add_zero,sub_zero,trace_sub,trace_add]
 have Z':trace (Q*U*V*Q*W)=0:=by
  rw [trace_mul_comm]
  have L:W*(Q*U*V*Q)=W*Q*(U*V)*Q:=by noncomm_ring
  rw [L,trace_mul_comm _ Q]
  have F:Q*(W*Q*(U*V))=(Q*W*Q)*(U*V):=by noncomm_ring
  rw [F,show Q*W*Q=0 from center_jordan_center C hC,zero_mul,trace_zero]
 rw [Z',add_zero]
 have HA:trace (Q*U*V*W)=(N:ℂ)⁻¹*cubic A B C:=by
  rw [Matrix.mul_assoc Q U V,Matrix.mul_assoc Q (U*V) W];exact center_trace_three _ _ _
 have HB:trace (U*Q*V*W)=(N:ℂ)⁻¹*cubic A B C:=by
  have L:U*Q*V*W=U*(Q*V*W):=by noncomm_ring
  rw [L,trace_mul_comm]
  have H:=center_trace_three B C A
  rw [←cyclic_cubic A B C] at H
  simpa only [←Matrix.mul_assoc] using H
 have HC:trace (U*V*Q*W)=(N:ℂ)⁻¹*cubic A B C:=by
  have L:U*V*Q*W=(U*V)*(Q*W):=by noncomm_ring
  rw [L,trace_mul_comm]
  have H:=center_trace_three C A B
  rw [cyclic_cubic C A B] at H
  simpa only [←Matrix.mul_assoc] using H
 rw [HA,HB,HC,jordan_trace_three A B C hA hB hC]
 have hn:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr hN
 field_simp;ring

#print axioms projected_trace_two
#print axioms projected_trace_three
end AdS5CFT4.Protected.CubicColor
