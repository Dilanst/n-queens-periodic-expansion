import ReinasFormulas.FondoTresA

/-! # Momentos gaussianos de los productos que entran en el coste tres

`L k` es (V+W)^k + (V−W)^k, con V y W gaussianas formales de varianzas 1/4 y 1/2. Cada producto se escribe en
monomios y se integra monomio a monomio. -/
namespace ReinasTercero.FondoTres
open Finset PowerSeries ReinasMarca
open ReinasC2Filas.Momentos (L potenciaW)
noncomputable section
set_option maxHeartbeats 2000000

theorem ft_L3 : L 3 = (2:ℕ)*varV^3 + (6:ℕ)*(varV*varW^2) := by unfold L; push_cast; ring

theorem ft_L4 : L 4 = (2:ℕ)*varV^4 + (12:ℕ)*(varV^2*varW^2) + (2:ℕ)*varW^4 := by unfold L; push_cast; ring

theorem ft_L5 : L 5 = (2:ℕ)*varV^5 + (20:ℕ)*(varV^3*varW^2) + (10:ℕ)*(varV*varW^4) := by
  unfold L; push_cast; ring

theorem ft_L6 : L 6 = (2:ℕ)*varV^6 + (30:ℕ)*(varV^4*varW^2) + (30:ℕ)*(varV^2*varW^4) + (2:ℕ)*varW^6 := by
  unfold L; push_cast; ring

theorem ft_L7 : L 7 = (2:ℕ)*varV^7 + (42:ℕ)*(varV^5*varW^2) + (70:ℕ)*(varV^3*varW^4) +
    (14:ℕ)*(varV*varW^6) := by
  unfold L; push_cast; ring

theorem ft_L8 : L 8 = (2:ℕ)*varV^8 + (56:ℕ)*(varV^6*varW^2) + (140:ℕ)*(varV^4*varW^4) +
    (56:ℕ)*(varV^2*varW^6) + (2:ℕ)*varW^8 := by
  unfold L; push_cast; ring

theorem ft_m333333 : wick (L 3^6) = 14833159425/4096 := by
  have h : L 3^6 =
      (64:ℕ)*(varV^18*varW^0) + (1152:ℕ)*(varV^16*varW^2) + (8640:ℕ)*(varV^14*varW^4) +
      (34560:ℕ)*(varV^12*varW^6) + (77760:ℕ)*(varV^10*varW^8) + (93312:ℕ)*(varV^8*varW^10) +
      (46656:ℕ)*(varV^6*varW^12) := by
    rw [ft_L3]; push_cast; ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

theorem ft_m33334 : wick (L 3^4*L 4) = 642306105/2048 := by
  have h : L 3^4*L 4 =
      (32:ℕ)*(varV^16*varW^0) + (576:ℕ)*(varV^14*varW^2) + (4064:ℕ)*(varV^12*varW^4) +
      (14208:ℕ)*(varV^10*varW^6) + (25056:ℕ)*(varV^8*varW^8) + (19008:ℕ)*(varV^6*varW^10) +
      (2592:ℕ)*(varV^4*varW^12) := by
    rw [ft_L3,ft_L4]; push_cast; ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

theorem ft_m3335 : wick (L 3^3*L 5) = 28676025/1024 := by
  have h : L 3^3*L 5 =
      (16:ℕ)*(varV^14*varW^0) + (304:ℕ)*(varV^12*varW^2) + (1952:ℕ)*(varV^10*varW^4) +
      (5472:ℕ)*(varV^8*varW^6) + (6480:ℕ)*(varV^6*varW^8) + (2160:ℕ)*(varV^4*varW^10) := by
    rw [ft_L3,ft_L5]; push_cast; ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

theorem ft_m3344 : wick (L 3^2*L 4^2) = 33031215/1024 := by
  have h : L 3^2*L 4^2 =
      (16:ℕ)*(varV^14*varW^0) + (288:ℕ)*(varV^12*varW^2) + (1904:ℕ)*(varV^10*varW^4) +
      (5568:ℕ)*(varV^8*varW^6) + (6640:ℕ)*(varV^6*varW^8) + (1824:ℕ)*(varV^4*varW^10) +
      (144:ℕ)*(varV^2*varW^12) := by
    rw [ft_L3,ft_L4]; push_cast; ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

theorem ft_m336 : wick (L 3^2*L 6) = 1583325/512 := by
  have h : L 3^2*L 6 =
      (8:ℕ)*(varV^12*varW^0) + (168:ℕ)*(varV^10*varW^2) + (912:ℕ)*(varV^8*varW^4) +
      (1808:ℕ)*(varV^6*varW^6) + (1128:ℕ)*(varV^4*varW^8) + (72:ℕ)*(varV^2*varW^10) := by
    rw [ft_L3,ft_L6]; push_cast; ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

theorem ft_m345 : wick (L 3*L 4*L 5) = 1701945/512 := by
  have h : L 3*L 4*L 5 =
      (8:ℕ)*(varV^12*varW^0) + (152:ℕ)*(varV^10*varW^2) + (912:ℕ)*(varV^8*varW^4) +
      (1904:ℕ)*(varV^6*varW^6) + (1000:ℕ)*(varV^4*varW^8) + (120:ℕ)*(varV^2*varW^10) := by
    rw [ft_L3,ft_L4,ft_L5]; push_cast; ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

theorem ft_m37 : wick (L 3*L 7) = 99225/256 := by
  have h : L 3*L 7 =
      (4:ℕ)*(varV^10*varW^0) + (96:ℕ)*(varV^8*varW^2) + (392:ℕ)*(varV^6*varW^4) + (448:ℕ)*(varV^4*varW^6) +
      (84:ℕ)*(varV^2*varW^8) := by
    rw [ft_L3,ft_L7]; push_cast; ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

theorem ft_m444 : wick (L 4^3) = 2406915/512 := by
  have h : L 4^3 =
      (8:ℕ)*(varV^12*varW^0) + (144:ℕ)*(varV^10*varW^2) + (888:ℕ)*(varV^8*varW^4) +
      (2016:ℕ)*(varV^6*varW^6) + (888:ℕ)*(varV^4*varW^8) + (144:ℕ)*(varV^2*varW^10) +
      (8:ℕ)*(varV^0*varW^12) := by
    rw [ft_L4]; push_cast; ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

theorem ft_m46 : wick (L 4*L 6) = 128115/256 := by
  have h : L 4*L 6 =
      (4:ℕ)*(varV^10*varW^0) + (84:ℕ)*(varV^8*varW^2) + (424:ℕ)*(varV^6*varW^4) + (424:ℕ)*(varV^4*varW^6) +
      (84:ℕ)*(varV^2*varW^8) + (4:ℕ)*(varV^0*varW^10) := by
    rw [ft_L4,ft_L6]; push_cast; ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

theorem ft_m55 : wick (L 5^2) = 102945/256 := by
  have h : L 5^2 =
      (4:ℕ)*(varV^10*varW^0) + (80:ℕ)*(varV^8*varW^2) + (440:ℕ)*(varV^6*varW^4) + (400:ℕ)*(varV^4*varW^6) +
      (100:ℕ)*(varV^2*varW^8) := by
    rw [ft_L5]; push_cast; ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

theorem ft_m8 : wick (L 8) = 8505/128 := by
  have h : L 8 =
      (2:ℕ)*(varV^8*varW^0) + (56:ℕ)*(varV^6*varW^2) + (140:ℕ)*(varV^4*varW^4) + (56:ℕ)*(varV^2*varW^6) +
      (2:ℕ)*(varV^0*varW^8) := by
    rw [ft_L8]; push_cast; ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

theorem ft_mv33333 : wick (varV*(L 3^5)) = 229592475/2048 := by
  have h : varV*(L 3^5) =
      (32:ℕ)*(varV^16*varW^0) + (480:ℕ)*(varV^14*varW^2) + (2880:ℕ)*(varV^12*varW^4) +
      (8640:ℕ)*(varV^10*varW^6) + (12960:ℕ)*(varV^8*varW^8) + (7776:ℕ)*(varV^6*varW^10) := by
    rw [ft_L3]; push_cast; ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

theorem ft_mv3334 : wick (varV*(L 3^3*L 4)) = 11083905/1024 := by
  have h : varV*(L 3^3*L 4) =
      (16:ℕ)*(varV^14*varW^0) + (240:ℕ)*(varV^12*varW^2) + (1312:ℕ)*(varV^10*varW^4) +
      (3168:ℕ)*(varV^8*varW^6) + (3024:ℕ)*(varV^6*varW^8) + (432:ℕ)*(varV^4*varW^10) := by
    rw [ft_L3,ft_L4]; push_cast; ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

theorem ft_mv335 : wick (varV*(L 3^2*L 5)) = 576675/512 := by
  have h : varV*(L 3^2*L 5) =
      (8:ℕ)*(varV^12*varW^0) + (128:ℕ)*(varV^10*varW^2) + (592:ℕ)*(varV^8*varW^4) +
      (960:ℕ)*(varV^6*varW^6) + (360:ℕ)*(varV^4*varW^8) := by
    rw [ft_L3,ft_L5]; push_cast; ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

theorem ft_mv344 : wick (varV*(L 3*L 4^2)) = 635985/512 := by
  have h : varV*(L 3*L 4^2) =
      (8:ℕ)*(varV^12*varW^0) + (120:ℕ)*(varV^10*varW^2) + (592:ℕ)*(varV^8*varW^4) +
      (1008:ℕ)*(varV^6*varW^6) + (296:ℕ)*(varV^4*varW^8) + (24:ℕ)*(varV^2*varW^10) := by
    rw [ft_L3,ft_L4]; push_cast; ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

theorem ft_mv36 : wick (varV*(L 3*L 6)) = 37125/256 := by
  have h : varV*(L 3*L 6) =
      (4:ℕ)*(varV^10*varW^0) + (72:ℕ)*(varV^8*varW^2) + (240:ℕ)*(varV^6*varW^4) + (184:ℕ)*(varV^4*varW^6) +
      (12:ℕ)*(varV^2*varW^8) := by
    rw [ft_L3,ft_L6]; push_cast; ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

theorem ft_mv45 : wick (varV*(L 4*L 5)) = 38985/256 := by
  have h : varV*(L 4*L 5) =
      (4:ℕ)*(varV^10*varW^0) + (64:ℕ)*(varV^8*varW^2) + (264:ℕ)*(varV^6*varW^4) + (160:ℕ)*(varV^4*varW^6) +
      (20:ℕ)*(varV^2*varW^8) := by
    rw [ft_L4,ft_L5]; push_cast; ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

theorem ft_mv7 : wick (varV*(L 7)) = 2835/128 := by
  have h : varV*(L 7) =
      (2:ℕ)*(varV^8*varW^0) + (42:ℕ)*(varV^6*varW^2) + (70:ℕ)*(varV^4*varW^4) + (14:ℕ)*(varV^2*varW^6) := by
    rw [ft_L7]; push_cast; ring
  rw [h]
  simp only [wick_suma,wick_nat,potenciaW]
  norm_num [momentoG]

end
end ReinasTercero.FondoTres
