import ReinasEnergia.CasillasMeta

namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2
noncomputable section
open scoped Classical
set_option maxHeartbeats 500000

variable {n : ℕ} {hn : 0 < n}

theorem soporteValido (u v : Etiqueta n hn) (h : activoGeo (v,u)) :
    validoGeo (soporteCruce hn u v h) ∧ geoMapa hn (soporteCruce hn u v h) = (v,u) :=
  Classical.choose_spec (geoTodos hn (v,u) h)

/-- La casilla activa se fija antes de aplicar los dos campos. -/
theorem pesosActivos (r : Fin n → Fin n → ℝ) (u v : Etiqueta n hn)
    (p : ParGeo n) (hp : validoGeo p) (he : geoMapa hn p = (v,u)) :
    mallaPesos hn r u v = r p.1 p.2.1 + proy (hojaFis u) (hojaFis v) := by
  have ha : activoGeo (v,u) := he ▸ geoImg hn p hp
  have hs := soporteValido u v ha
  have eq := geoUno hn hs.1 hp (hs.2.trans he.symm)
  simp only [mallaPesos,Matrix.of_apply,dif_pos ha,eq]

theorem pesosInactivos (r : Fin n → Fin n → ℝ) (u v : Etiqueta n hn)
    (h : ¬ activoGeo (v,u)) :
    mallaPesos hn r u v = proy (hojaFis u) (hojaFis v) := by
  simp only [mallaPesos,Matrix.of_apply,dif_neg h,zero_add]

theorem pesosDiagonal (r : Fin n → Fin n → ℝ) (u : Etiqueta n hn) :
    mallaPesos hn r u u = proy (hojaFis u) (hojaFis u) := by
  apply pesosInactivos
  intro h
  exact h.1.1 (by unfold detL; ring)

theorem pesosPerfil : LeyPesosPerfil := by
  intro n hn P
  ext u v
  change mallaPesos hn (peso P) u v = Hfis P (lineaFis u) (lineaFis v)
  by_cases h : activoGeo (v,u)
  · obtain ⟨⟨i,j,a,b⟩,hp,he⟩ := geoTodos hn (v,u) h
    rw [pesosActivos _ _ _ _ hp he]
    have eu : lineaFis u = caras i j a :=
      (congrArg (fun p => lineaFis p.2) he).symm.trans (geoFoto hn i j a)
    have ev : lineaFis v = caras i j b :=
      (congrArg (fun p => lineaFis p.1) he).symm.trans (geoFoto hn i j b)
    change peso P i j + proy (lineaFis u).1 (lineaFis v).1 = _
    rw [eu,ev]
    have hcoef := geoCoefCaras P (fun _ => 1) i j (a:=a) (b:=b) hp
    simp only [geoCoef,mul_one] at hcoef
    exact (eq_sub_iff_add_eq.mp hcoef.symm)
  · rw [pesosInactivos _ _ _ h]
    change proy (lineaFis u).1 (lineaFis v).1 = _
    change ¬ (lineaFis v).2 ∈ activo (lineaFis u) (lineaFis v).1 at h
    rw [Hfis,if_neg h,zero_add]

theorem pesosEntradas : LeyPesosEntradas := by
  intro n hn r t c hc
  constructor
  · intro h i j
    let p : ParGeo n := (i,j,0,1)
    have hp : validoGeo p := by change (0:Fin 4) ≠ 1; decide
    have he := h (geoMapa hn p).2 (geoMapa hn p).1
    rw [Matrix.sub_apply,pesosActivos r (geoMapa hn p).2 (geoMapa hn p).1 p hp rfl,
      pesosActivos t (geoMapa hn p).2 (geoMapa hn p).1 p hp rfl,
      add_sub_add_right_eq_sub] at he
    exact he
  · intro h u v
    rw [Matrix.sub_apply]
    by_cases ha : activoGeo (v,u)
    · obtain ⟨p,hp,he⟩ := geoTodos hn (v,u) ha
      rw [pesosActivos _ _ _ p hp he,pesosActivos _ _ _ p hp he,add_sub_add_right_eq_sub]
      exact h _ _
    · rw [pesosInactivos _ _ _ ha,pesosInactivos _ _ _ ha,sub_self,abs_zero]
      exact hc

theorem inversaCasillas : LeyInversaCasillas := by
  intro P hp
  obtain ⟨δ,hd,hle,N,M,hH,hc,hq,hK,hM,_,aplica⟩ := inversaFisica hp
  refine ⟨δ,hd,hle,N,M,hH,hc,hq,hK,hM,?_⟩
  intro T C a e ha he
  obtain ⟨n₀,H⟩ := aplica a e ha he
  refine ⟨n₀,?_⟩
  intro n hn kn J h r t p h₁ h₂ heq
  have h0 : 0 ≤ h := by unfold h; positivity
  apply H n hn kn _ _ p
  · rw [← pesosPerfil kn P]
    exact (pesosEntradas kn r (peso P) (mul_nonneg ha (pow_nonneg h0 2))).mpr h₁
  · exact (pesosEntradas kn r t (mul_nonneg he (pow_nonneg h0 (p+1)))).mpr h₂
  · rcases Nat.eq_zero_or_pos p with hz|hz
    · right
      rw [heq hz,pesosPerfil]
    · exact Or.inl hz

end
end ReinasEnergia
