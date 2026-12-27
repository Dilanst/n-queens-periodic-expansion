import ReinasMomentos.CuadradoMeta

namespace ReinasMomentos
open ReinasNewton ReinasOperador
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000

variable {n : ℕ}

theorem sumaParDoble (x : ℝ) : (∑ _ ∈ parDoble, x) = 2*x := by
  simp [parDoble, sum_const, nsmul_eq_mul]

theorem productoParDoble (x : ℝ) : (∏ _ ∈ parDoble, x) = x^2 := by
  simp [parDoble, prod_const]

theorem redDoble (f : ∀ n, Fin n → Fin n → ℝ) :
    normalizada casillasDobles 2
      (red parDoble pesoDoble (leeCasillas miraDoble f)) = masaCuadrada f := by
  funext n
  simp only [normalizada, casillasDobles, red, leeCasillas, miraDoble, pesoDoble, one_mul,
    productoParDoble, Fintype.sum_prod_type, masaCuadrada]

theorem productoInicialDos (Y : Caminos) (z : Fin n × Fin n) :
    productoRed parDoble miraDoble Y 0 n z = (aprox (Y n) 0 z.1 z.2)^2 := by
  exact productoParDoble _

theorem redInicialDos (Y : Caminos) :
    momentoProducto casillasDobles 2 parDoble pesoDoble miraDoble Y (fun _ => 1) 0 =
    masaInicialDos Y := by
  funext n
  simp only [momentoProducto,normalizada,casillasDobles,productoInicialDos,pow_zero,
    Nat.factorial_zero,Nat.cast_one,div_one,mul_one,pesoDoble,one_mul,Fintype.sum_prod_type,
    masaInicialDos,masaCuadrada]

theorem cargaParDoble (hn : 0 < n) (X : ∀ n, Tabla n) (u : Indice n → ℝ) :
    parFisico (carga casillasDobles 2 parDoble pesoDoble miraDoble (quieta X) n) u =
     (-2/3:ℝ) * parFisico (fuenteDos X n) u := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ep (z : Fin n × Fin n) :
      productoRed parDoble miraDoble (quieta X) 0 n z = (p (X n) z.1 z.2)^2 :=
    productoInicialDos (quieta X) z
  rw [observaCarga]
  simp only [casillasDobles,pesoDoble,one_mul,ep,miraDoble,sumaParDoble,
    parFisico,fuenteDos,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    masas,mul_zero,zero_mul,sum_const_zero,add_zero]
  rw [sum_div,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  field_simp
  ring

theorem lecturaCuadrada : LeyLecturaCuadrada := by
  intro n hn X Y v hv
  let b := fuente (inicial Y n)
  have hb := gramAdjunta hn (quieta X) b
  unfold lecturaReal
  rw [← reciprocidad hb (gramAdjunta hn (quieta X) _), cargaParDoble hn, reciprocidad hb hv]

theorem datosCuadrado {F : Perfil} {Y : Caminos}
    (h : ∀ n ≥ 128, Trayecto F n (Y n)) :
    DatosProducto F Y casillasDobles 2 pesoDoble := by
  refine ⟨128,1,1,zero_le_one,zero_le_one,?_⟩
  intro n hn _
  refine ⟨h n hn,?_,?_⟩
  · simp [casillasDobles,pow_two]
  · intro z _
    simp [pesoDoble]

theorem corteCuadrado : LeyCorteCuadrado := by
  intro F X Y hf hg hx v hv a b ha hb hc
  have hm : Corte (momentoProducto casillasDobles 2 parDoble pesoDoble miraDoble Y
      (fun _ => 1) 0) a 3 := by rw [redInicialDos]; exact ha
  have h := (equilibrioDual hf hg (X:=X)
    (fun n hn => ⟨(hx n hn).1,(hx n hn).2.1⟩)
    (datosCuadrado (Y:=Y) (fun n hn => (hx n hn).2.2)) parDoble miraDoble).2.2 a b hm hb hc
  rw [redDoble] at h
  refine h.trans ?_
  let D := lecturaReal casillasDobles 2 parDoble pesoDoble miraDoble Y X
  have he (n : ℕ) (hn : 128 ≤ n) (hp : 0 < n) :
      D n = observaDos Y v n := lecturaCuadrada hp X Y (v n) (hv n hn)
  have ep : ErrorO 2 (fun n => D n - observaDos Y v n) := by
    refine ⟨0,128,le_rfl,?_⟩
    intro n hn hp
    simp [he n hn hp]
  have em : ErrorO 2 (fun n => observaDos Y v n - D n) := by
    refine ⟨0,128,le_rfl,?_⟩
    intro n hn hp
    simp [he n hn hp]
  exact ⟨pasaCorte em,pasaCorte ep⟩

theorem cuadradoReal : LeyCuadradoReal := by
  intro F X Y hf hg hx a b ha hb
  have hv (n : ℕ) (hn : 128 ≤ n) :
      GramFirme (inicial (quieta X) n) (fuenteDos X n) (respuestaDos X n) :=
    gramAdjunta (by omega) (quieta X) _
  exact (corteCuadrado hf hg hx hv a b ha (hb.1 0 (by decide)) (hb.1 1 le_rfl)).2 hb

end
end ReinasMomentos
